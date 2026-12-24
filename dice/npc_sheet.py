"""GM-only Google Sheets snapshots, isolated from PC and CoC collections."""
import asyncio
import csv
import io
import re

import aiohttp
import discord
from pymongo.errors import PyMongoError, DuplicateKeyError

import pbta

STATS = ('忠誠', '狡詐', '聰穎', '英勇', '魔法')
LIMIT = 512 * 1024


def sheet_id(url):
    match = re.fullmatch(r'https://docs\.google\.com/spreadsheets/(?:u/\d+/)?d/([\w-]{15,120})(?:[/?#].*)?', url.strip(), re.ASCII)
    if not match:
        raise ValueError('請貼上 Google 試算表的完整連結。')
    return match[1]


def parse(raw):
    rows = csv.reader(io.StringIO(raw.decode('utf-8-sig')), strict=True)
    header = [s.strip() for s in next(rows, [])]
    keys = ('NPC 名稱', *STATS)
    if any(header.count(k) != 1 for k in keys):
        raise ValueError('請確認 PbtA 分頁有且只有一組欄名：' + '、'.join(keys))
    cols = [header.index(k) for k in keys]
    cards = {}
    for i, row in enumerate(rows, 2):
        name, *values = [row[j].strip() if j < len(row) else '' for j in cols]
        if not name and not any(values):
            continue
        if not name or len(name) > 40 or re.search(r'[\r\n@<>]', name) or name in cards:
            raise ValueError(f'第 {i} 列姓名空白、重複、超過 40 字或含特殊符號。')
        if not all(re.fullmatch(r'[+-]?[0-9]{1,2}', x) for x in values):
            raise ValueError(f'第 {i} 列五項屬性都須填入整數（-99 至 99），零請填 0。')
        cards[name] = list(map(int, values))
    if not 1 <= len(cards) <= 500:
        raise ValueError('PbtA 分頁需要 1 至 500 位 NPC。')
    return [{'name': k, 'values': v} for k, v in cards.items()]


async def download(key):
    url = f'https://docs.google.com/spreadsheets/d/{key}/gviz/tq'
    async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=15)) as session:
        async with session.get(url, params={'tqx':'out:csv','sheet':'PbtA','headers':'1','range':'A1:F'}) as res:
            if res.status != 200 or res.content_type == 'text/html':
                raise ValueError('讀不到 PbtA，請確認連結、分頁名稱和「知道連結的人可檢視」權限。')
            data = bytearray()
            async for chunk in res.content.iter_chunked(16384):
                data.extend(chunk)
                if len(data) > LIMIT:
                    raise ValueError('試算表超過 512 KB。')
    return parse(data)


class Origin:
    """Bind a private panel to one GM and the exact original channel or thread."""
    def __init__(self, guild, channel, user):
        self.guild = guild
        self.channel = channel
        self.uid = user.id
        self.label = discord.utils.escape_markdown(f'{guild.name} ／ #{channel.name}')

    def resolve(self, ctx, public=False):
        guild = ctx.client.get_guild(self.guild.id)
        channel = guild.get_channel_or_thread(self.channel.id) if guild else None
        member = guild.get_member(self.uid) if guild else None
        if (ctx.user.id != self.uid or not channel or not member or
                not ctx.client.pbta_is_gm(guild.id, channel.id, self.uid)):
            raise ValueError('失去原頻道 GM 權限或頻道已失效，請重新開啟面板。')
        perms = channel.permissions_for(member)
        thread = isinstance(channel, discord.Thread)
        if not perms.view_channel or (thread and channel.is_private() and
                not perms.manage_threads and not channel.get_member(self.uid)):
            raise ValueError('你已無法查看原頻道。')
        if public and not (perms.send_messages_in_threads if thread else perms.send_messages):
            raise ValueError('你已無法在原頻道發言。')
        return channel

    async def check(self, ctx):
        try:
            self.resolve(ctx)
            return True
        except ValueError as exc:
            await report(ctx, exc)
            return False


class Bound:
    """Keep interaction replies in DM while database queries use the original scope."""
    def __init__(self, ctx, origin):
        self.origin = origin
        self.guild, self.channel = origin.guild, origin.channel
        self.user, self.client = ctx.user, ctx.client
        self.response, self.followup = ctx.response, ctx.followup


def bind(ctx, origin):
    return Bound(ctx, origin) if origin else ctx


class RollChoice(discord.ui.View):
    def __init__(self, origin, roll):
        super().__init__(timeout=300)
        self.origin, self.roll = origin, roll

    async def run(self, ctx, public):
        try:
            self.origin.resolve(ctx, public)
            await ctx.response.defer(thinking=True)
            result = await self.roll(ctx)
            target = self.origin.resolve(ctx, public)
            if public:
                try:
                    await target.send(result, allowed_mentions=discord.AllowedMentions.none())
                except discord.HTTPException:
                    result = '無法確認公開發送是否成功，請先查看原頻道。\n' + result
                else:
                    result = f'已公開至 {self.origin.label}。'
            else:
                result = '暗骰｜' + result
            await ctx.followup.send(result, allowed_mentions=discord.AllowedMentions.none())
        except ERRORS as exc:
            await report(ctx, exc)

    @discord.ui.button(label='暗骰（僅私訊）', style=discord.ButtonStyle.primary, row=2)
    async def private(self, ctx, button):
        await self.run(ctx, False)

    @discord.ui.button(label='公開擲骰', style=discord.ButtonStyle.secondary, row=2)
    async def public(self, ctx, button):
        await self.run(ctx, True)


def collection(ctx):
    if getattr(ctx, "origin", None):
        ctx.origin.resolve(ctx)
    if not ctx.guild or not ctx.client.pbta_is_gm(ctx.guild.id, ctx.channel.id, ctx.user.id):
        raise ValueError('僅限本頻道 GM。首次登記請輸入 .drgm addgm')
    return pbta.database(ctx).pbta_npc_sheets


async def current(ctx):
    return await asyncio.to_thread(collection(ctx).find_one, {'_id': pbta.scope(ctx)})


async def sync(ctx, key, version):
    collection(ctx)
    cards = await download(key)
    query = {'_id': pbta.scope(ctx), 'version': version if version is not None else {'$exists': False}}
    try:
        result = await asyncio.to_thread(collection(ctx).update_one, query,
            {'$set': {'key':key, 'cards':cards}, '$inc':{'version':1}}, upsert=version is None)
    except DuplicateKeyError:
        result = None
    if not result or not (result.matched_count or result.upserted_id):
        raise ValueError('清單已被更新，請重新開啟面板。')
    return len(cards)


async def report(ctx, exc):
    if isinstance(exc, PyMongoError):
        msg = '資料庫連線異常，請稍後重新查看清單。'
    elif isinstance(exc, (UnicodeError, csv.Error, aiohttp.ClientError, asyncio.TimeoutError)):
        msg = '讀取失敗，請確認試算表權限與格式後重試。原清單已保留。'
    else:
        msg = str(exc)
    send = ctx.followup.send if ctx.response.is_done() else ctx.response.send_message
    await send(msg, ephemeral=True)


ERRORS = (ValueError, csv.Error, aiohttp.ClientError, asyncio.TimeoutError, PyMongoError)


async def refresh(ctx, key, version):
    await ctx.response.defer(ephemeral=True, thinking=True)
    try:
        count = await sync(ctx, key, version)
        await ctx.followup.send(f'本頻道已同步 {count} 位 NPC。按「PbtA 擲骰」選角色。', ephemeral=True)
    except ERRORS as exc:
        await report(ctx, exc)


class Source(discord.ui.Modal, title='用 PbtA 分頁取代本頻道同步清單'):
    url = discord.ui.TextInput(label='試算表連結（知道連結的人可檢視）', max_length=500)

    def __init__(self, version, origin=None):
        self.origin = origin
        super().__init__()
        self.version = version

    async def on_submit(self, interaction):
        try:
            await refresh(bind(interaction, self.origin), sheet_id(self.url.value), self.version)
        except ValueError as exc:
            await report(interaction, exc)


async def start(ctx, action, origin=None):
    ctx = bind(ctx, origin)
    try:
        doc = await current(ctx)
        if action == 'bind' or not doc:
            await ctx.response.send_modal(Source(doc['version'] if doc else None, origin))
        elif action == 'sync':
            await refresh(ctx, doc['key'], doc['version'])
        else:
            await ctx.response.send_message('選擇 NPC 和屬性，再選暗骰或公開擲骰。', view=Picker(doc, origin=origin), ephemeral=True)
    except ERRORS as exc:
        await report(ctx, exc)


class Picker(discord.ui.View):
    def __init__(self, doc, page=0, chosen=None, origin=None):
        self.origin = origin
        super().__init__(timeout=300)
        self.version = doc['version']
        cards = doc['cards']
        offset = page * 25
        options = [discord.SelectOption(label=c['name'], value=str(i), default=i==chosen)
                   for i,c in enumerate(cards[offset:offset+25], offset)]
        menu = discord.ui.Select(placeholder='選擇角色', options=options, row=0)

        async def pick(ctx):
            await self.show(ctx, page, int(menu.values[0]))
        menu.callback = pick
        self.add_item(menu)
        if chosen is not None:
            for j,(stat,value) in enumerate(zip(STATS,cards[chosen]['values'])):
                button = discord.ui.Button(label=f'{stat} {value:+}', row=1, style=discord.ButtonStyle.primary)

                async def roll(ctx, index=j):
                    await self.show(ctx, page, chosen, index)
                button.callback = roll
                self.add_item(button)
        for label,target in [('上一頁',page-1),('下一頁',page+1)]:
            if 0 <= target*25 < len(cards):
                nav = discord.ui.Button(label=label,row=2)

                async def change(ctx, n=target):
                    await self.show(ctx,n)
                nav.callback = change
                self.add_item(nav)

    async def show(self, ctx, page, chosen=None, stat=None):
        try:
            doc = await current(bind(ctx, self.origin))
            if not doc or doc['version'] != self.version:
                raise ValueError('清單已更新，請重新按「PbtA 擲骰」。')
            if stat is None:
                await ctx.response.edit_message(view=Picker(doc,page,chosen,self.origin))
                return
            async def roll(click):
                latest = await current(bind(click, self.origin))
                if not latest or latest['version'] != self.version:
                    raise ValueError('清單已更新，請重新按「PbtA 擲骰」。')
                card = latest['cards'][chosen]
                mod = card['values'][stat]
                a,b,_,total,outcome = click.client.pbta_roller(f'2d6{mod:+}')
                name = discord.utils.escape_markdown(card['name'])
                return f"**{name}｜{STATS[stat]}**　{a} + {b} {mod:+} = **{total}**　{outcome}"

            if self.origin:
                name = discord.utils.escape_markdown(doc['cards'][chosen]['name'])
                await ctx.response.send_message(
                    f"{name} ｜ {STATS[stat]}　公開目的地：{self.origin.label}",
                    view=RollChoice(self.origin, roll), allowed_mentions=discord.AllowedMentions.none())
            else:
                await ctx.response.send_message(await roll(ctx), allowed_mentions=discord.AllowedMentions.none())
        except ERRORS as exc:
            await report(ctx, exc)
