"""Discord scheduling polls. Only aggregated answers are published."""
import asyncio
import re
from datetime import date, datetime, timedelta, timezone

from weakref import WeakValueDictionary

import discord
from pymongo.errors import PyMongoError

TZ = timezone(timedelta(hours=8))
ROLES = ('能參加', '不確定', '我能當 GM')
PERIODS = ('早', '中', '晚')
LOCKS = WeakValueDictionary()


def parse_dates(raw, today=None):
    today = today or datetime.now(TZ).date()
    days = set()
    for token in re.split(r'[\s,，、]+', raw.strip()):
        if not token:
            continue
        match = re.fullmatch(r'(?:(\d{4})[-/])?(\d{1,2})[-/](\d{1,2})', token)
        if not match:
            raise ValueError('日期請填 12/25 或 2027-01-02，多個日期用空格隔開。')
        y, m, d = match.groups()
        year = int(y) if y else today.year + ((int(m), int(d)) < (today.month, today.day))
        try:
            day = date(year, int(m), int(d))
        except ValueError:
            raise ValueError('有日期不存在，請確認年月日。') from None
        if day < today:
            raise ValueError('請選今天或未來的日期。')
        days.add(day.isoformat())
    if not 1 <= len(days) <= 7:
        raise ValueError('每張約團表請填 1～7 個不同日期。')
    return sorted(days)


def day_label(day):
    when = date.fromisoformat(day)
    return f"{when.year}/{when.month}/{when.day}（{'一二三四五六日'[when.weekday()]}）"


def poll_embed(poll):
    counts = [[0, 0, 0] for _ in range(3 * len(poll['dates']))]
    for answers in poll['votes'].values():
        for role, slots in enumerate(answers):
            for slot in slots:
                counts[slot][role] += 1
    needed = poll['needed']
    lines = [f"每場需要 **1 位 GM ＋ {needed} 位玩家**，不確定不計入成團人數。"]
    if poll['note']:
        lines.append(discord.utils.escape_markdown(poll['note']))
    ready = 0
    for i, day in enumerate(poll['dates']):
        lines.append('\n**' + day_label(day) + '**')
        for j, period in enumerate(PERIODS):
            yes, maybe, gm = counts[i * 3 + j]
            ok = gm and yes >= needed
            ready += int(bool(ok))
            status = '✅ 可成團' if ok else ('🟡 有 GM' if gm else '待 GM')
            lines.append(f'{period}　{yes}/{needed} 人　不確定 {maybe}　{status}')
    title = ('【已截止】' if poll['closed'] else '') + poll['title']
    embed = discord.Embed(title=title, description='\n'.join(lines), color=0x218465 if ready else 0x496589)
    embed.set_footer(text=f'台灣時間 ｜ {ready} 個時段可成團 ｜ 僅公開統計，實際開團時間由發起人確認')
    return embed


def apply_vote(poll, user, selections, expected):
    if poll['closed']:
        raise ValueError('這張約團表已截止。')
    if poll['votes'].get(user) != expected:
        raise ValueError('你已在其他視窗更新過，請重新開啟填寫。')
    slots = [n for group in selections for n in group]
    if len(slots) != len(set(slots)):
        raise ValueError('同一時段只能選一種身分，請取消重複的勾選。')
    if any(n < 0 or n >= len(poll['dates']) * 3 for n in slots):
        raise ValueError('時段無效，請重新開啟填寫。')
    taken = {n for uid, vote in poll['votes'].items() if uid != user for n in vote[2]}
    if taken.intersection(selections[2]):
        raise ValueError('這個時段已有 GM 認領，請改選其他時段。')
    if slots:
        poll['votes'][user] = selections
    else:
        poll['votes'].pop(user, None)


def collection(ctx):
    client = ctx.client.party_client
    if client is None:
        raise ValueError('尚未連接約團資料庫。')
    return client['dicebot_db']['party_polls']


def check_post(ctx):
    perms = ctx.permissions
    if not (perms.send_messages_in_threads if isinstance(ctx.channel, discord.Thread) else perms.send_messages):
        raise ValueError('你沒有在這裡發言的權限。')


async def load(ctx, key):
    check_post(ctx)
    doc = await asyncio.to_thread(collection(ctx).find_one, {'_id': key, 'channel': ctx.channel.id,
                                                              'guild': ctx.guild.id})
    if not doc:
        raise ValueError('這張約團表已不存在。')
    return doc


async def respond_error(ctx, error):
    text = str(error) if isinstance(error, ValueError) else '約團服務暫時無法使用，請稍後重新開啟確認。'
    if ctx.response.is_done():
        await ctx.edit_original_response(content=text)
    else:
        await ctx.response.send_message(text, ephemeral=True)


class PollView(discord.ui.View):
    async def on_error(self, interaction, error, item):
        if isinstance(error, (ValueError, PyMongoError, discord.HTTPException)):
            await respond_error(interaction, error)
        else:
            await super().on_error(interaction, error, item)


class CreatePoll(discord.ui.Modal, title='發起約團'):
    name = discord.ui.TextInput(label='團名', placeholder='寂靜之音', max_length=80)
    days = discord.ui.TextInput(label='候選日期（最多 7 天，省略年份取下一個該日期）',
                                placeholder='12/25 12/26 2027-01-02', max_length=160)
    number = discord.ui.TextInput(label='至少需要幾位玩家？不含 GM', placeholder='4', max_length=2)
    note = discord.ui.TextInput(label='時段說明或備註（選填）', placeholder='早 9 點、中 14 點、晚 20 點',
                                required=False, style=discord.TextStyle.paragraph, max_length=300)

    async def on_submit(self, ctx):
        check_post(ctx)
        if not self.name.value.strip() or not re.fullmatch('[1-9][0-9]?', self.number.value.strip()):
            raise ValueError('請填團名及 1～99 的玩家人數。')
        poll = dict(guild=ctx.guild.id, channel=ctx.channel.id, owner=ctx.user.id,
                    title=self.name.value.strip(), dates=parse_dates(self.days.value),
                    needed=int(self.number.value), note=self.note.value.strip(), votes={}, closed=False, rev=0)
        await ctx.response.defer(ephemeral=True, thinking=True)
        db = collection(ctx)
        try:
            msg = await ctx.channel.send(embed=poll_embed(poll), allowed_mentions=discord.AllowedMentions.none())
        except discord.Forbidden:
            raise ValueError('請先讓骰娘能在這裡發言及嵌入連結。') from None
        poll['_id'] = msg.id
        try:
            await asyncio.to_thread(db.insert_one, poll)
            await msg.edit(view=Board())
        except (PyMongoError, discord.HTTPException):
            await msg.delete()
            raise
        await ctx.edit_original_response(content=f'已發布約團表：{msg.jump_url}')

    async def on_error(self, interaction, error):
        if isinstance(error, (ValueError, PyMongoError, discord.HTTPException)):
            await respond_error(interaction, error)
        else:
            await super().on_error(interaction, error)


async def update(ctx, key, board, change, ballot=False):
    await ctx.response.defer(ephemeral=True, thinking=not ballot)
    async with LOCKS.setdefault(key, asyncio.Lock()):
        poll = await load(ctx, key)
        change(poll)
        rev = poll['rev']
        poll['rev'] += 1
        result = await asyncio.to_thread(collection(ctx).replace_one, {'_id':key, 'rev':rev}, poll)
        if not result.matched_count:
            raise ValueError('有人剛更新了約團表，請重新開啟再試。')
        try:
            await board.edit(embed=poll_embed(poll), view=Board(poll['closed']))
        except discord.HTTPException:
            await ctx.edit_original_response(content='已儲存，但看板更新失敗。請按「更新統計」。', view=None)
            return
    await ctx.edit_original_response(content='已更新約團表。', view=None)


class SlotSelect(discord.ui.Select):
    def __init__(self, poll, role, selected):
        options = [discord.SelectOption(label=f'{ROLES[role]} ｜ {day_label(day)} {period}',
                                        value=str(i*3+j), default=i*3+j in selected)
                   for i, day in enumerate(poll['dates']) for j, period in enumerate(PERIODS)]
        super().__init__(placeholder=ROLES[role] + '（可複選）', min_values=0,
                         max_values=len(options), options=options, row=role)
        self.role = role

    async def callback(self, ctx):
        self.view.answers[self.role] = sorted(map(int, self.values))
        for option in self.options:
            option.default = option.value in self.values
        await ctx.response.edit_message(view=self.view)


class Ballot(PollView):
    def __init__(self, poll, uid, board):
        super().__init__(timeout=600)
        self.uid, self.board, self.key = uid, board, poll['_id']
        self.expected = poll['votes'].get(uid)
        self.answers = [list(group) for group in (self.expected or [[], [], []])]
        for role, selected in enumerate(self.answers):
            self.add_item(SlotSelect(poll, role, selected))

    async def interaction_check(self, ctx):
        return str(ctx.user.id) == self.uid

    @discord.ui.button(label='儲存', style=discord.ButtonStyle.success, row=3)
    async def save(self, ctx, button):
        await update(ctx, self.key, self.board, lambda p: apply_vote(p, self.uid, self.answers, self.expected), ballot=True)
        self.stop()


class Board(PollView):
    def __init__(self, closed=False):
        super().__init__(timeout=None)
        self.vote.disabled = closed
        self.toggle.label = '重新開放' if closed else '截止填寫'

    @discord.ui.button(label='填寫／修改', custom_id='party:vote', style=discord.ButtonStyle.primary)
    async def vote(self, ctx, button):
        await ctx.response.defer(ephemeral=True, thinking=True)
        poll = await load(ctx, ctx.message.id)
        if poll['closed']:
            raise ValueError('這張約團表已截止。')
        await ctx.edit_original_response(content='每個時段限選一種身分，選完請按「儲存」。清空三欄並儲存即可撤回。'
                                         '公開看板只顯示人數，系統會記錄 Discord ID 供修改。認領 GM 只用於排程。',
                                         view=Ballot(poll, str(ctx.user.id), ctx.message))

    @discord.ui.button(label='截止填寫', custom_id='party:toggle')
    async def toggle(self, ctx, button):
        def change(poll):
            if ctx.user.id != poll['owner']:
                raise ValueError('只有發起人可以截止或重新開放。')
            poll['closed'] = not poll['closed']
        await update(ctx, ctx.message.id, ctx.message, change)

    @discord.ui.button(label='更新統計', custom_id='party:refresh')
    async def refresh(self, ctx, button):
        await ctx.response.defer(ephemeral=True, thinking=True)
        async with LOCKS.setdefault(ctx.message.id, asyncio.Lock()):
            poll = await load(ctx, ctx.message.id)
            await ctx.message.edit(embed=poll_embed(poll), view=Board(poll['closed']))
        await ctx.edit_original_response(content='統計已更新。')


class Launch(PollView):
    def __init__(self):
        super().__init__(timeout=None)

    @discord.ui.button(label='發起約團', custom_id='party:start', style=discord.ButtonStyle.primary)
    async def start(self, ctx, button):
        await ctx.response.send_modal(CreatePoll())
