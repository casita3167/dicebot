"""Channel-specific PbtA rules, characters and moves."""
import asyncio
import re
import json
from types import SimpleNamespace
from uuid import uuid4

import discord
from pymongo.errors import PyMongoError


def words(text):
    return re.findall(r'[^\s,，、]+', text.strip())


def label(raw):
    value = raw.strip()
    if not 1 <= len(value) <= 30 or re.search(r'[\n\r@<>]', value) or re.match(r'2d6', value, re.I):
        raise ValueError('名稱請用 1～30 個字，避免標註、換行或以 2d6 開頭。')
    return value


def numbers(raw, count):
    items = words(raw)
    if len(items) != count or not all(re.fullmatch(r'[+-]?[0-9]{1,2}', v) for v in items):
        raise ValueError(f'請依屬性順序填 {count} 個整數（-99～99），用空格隔開。')
    return list(map(int, items))


def rules(name, attributes, allocation):
    stats = [label(x) for x in words(attributes)]
    if not 1 <= len(stats) <= 20 or len(set(stats)) != len(stats):
        raise ValueError('請填 1～20 個不重複的屬性。')
    pool, templates = [], {}
    raw = allocation.strip()
    if ':' in raw or '：' in raw:
        for line in raw.splitlines():
            if not line.strip():
                continue
            parts = re.split('[:：]', line, maxsplit=1)
            if len(parts) != 2:
                raise ValueError('每行填一個模板，例如「學者：0 1 2 -1 1」。')
            key = label(parts[0])
            if key.startswith('$') or '.' in key:
                raise ValueError('模板名稱請避開句點或開頭的 $。')
            if key in templates or len(templates) >= 25:
                raise ValueError('模板名稱不能重複，最多 25 個。')
            templates[key] = numbers(parts[1], len(stats))
    elif raw:
        pool = numbers(raw, len(stats))
    return dict(name=label(name), stats=stats, pool=pool, templates=templates)


def character(config, name, raw):
    template = raw.strip() if config['templates'] else ''
    if config['templates']:
        if template not in config['templates']:
            raise ValueError('請填寫 GM 設定的模板名稱。')
        values = config['templates'][template]
    else:
        values = numbers(raw, len(config['stats']))
        if config['pool'] and sorted(values) != sorted(config['pool']):
            raise ValueError('分配的數值不符。請使用這組數字，每個數字依出現次數分配：' +
                             ' '.join(map(str, config['pool'])))
    return dict(name=label(name), values=values, template=template)


def totals(card):
    return [base + bonus for base, bonus in zip(card['values'], card.get('bonus', [0] * len(card['values'])))]


async def change_points(ctx, config, uid, card, *, grant=None, stat=None, refund=False):
    """Compare-and-set the exact card version shown in the private panel."""
    if not card:
        raise ValueError('這位玩家尚未在本頻道建立角色。')
    if config != await rulebook(ctx):
        raise ValueError('規則已更新，請重新開啟面板。')
    points = card.get('points', 0)
    bonus = list(card.get('bonus', [0] * len(config['stats'])))
    if grant is not None:
        check_gm(ctx)
        if not grant or abs(grant) > 99 or points + grant < 0:
            raise ValueError('每次可發放或收回 1～99 點，不能超過尚未使用的點數。')
        points += grant
        event = f'GM 調整點數 {grant:+d}'
    else:
        if stat not in config['stats']:
            raise ValueError('請選擇有效的屬性。')
        i = config['stats'].index(stat)
        if refund:
            check_gm(ctx)
            if not bonus[i]:
                raise ValueError('這項屬性沒有可退回的升級點。')
            points += 1
            bonus[i] -= 1
            event = f'GM 退回「{stat}」1 點'
        else:
            if uid != ctx.user.id or points < 1:
                raise ValueError('只能使用自己的剩餘點數。')
            if config.get('cap') is not None and totals(card)[i] >= config['cap']:
                raise ValueError('這項屬性已達升級上限，未扣點。')
            points -= 1
            bonus[i] += 1
            event = f'{stat} +1（目前 {card["values"][i]+bonus[i]:+d}）'
    key = profile_id(ctx, config, uid)
    if key != card['_id']:
        raise ValueError('角色不符，請重新選擇。')
    query = {'_id': key, 'version': card.get('version')}
    changes = {'points': points, 'bonus': bonus, 'version': uuid4().hex}
    entry = {'by': str(ctx.user.id), 'event': event, 'remaining': points}
    result = await asyncio.to_thread(database(ctx).pbta_characters.update_one, query,
        {'$set': changes, '$push': {'advances': {'$each': [entry], '$slice': -30}}})
    if not result.matched_count:
        raise ValueError('角色已更新，這次沒有扣點或發點。請重新開啟面板。')
    return f"{card['name']} ｜ {event}，剩餘 {points} 點。"


class PointsView(discord.ui.View):
    async def on_error(self, ctx, error, item):
        if not isinstance(error, (ValueError, PyMongoError)):
            return await super().on_error(ctx, error, item)
        message = str(error) if isinstance(error, ValueError) else '資料庫暫時無法連線，請重新開啟面板確認點數。'
        if ctx.response.is_done():
            await ctx.edit_original_response(content=message, view=None)
        else:
            await ctx.response.send_message(message, ephemeral=True)


class ConfirmPoint(PointsView):
    def __init__(self, config, uid, card, **change):
        super().__init__(timeout=120)
        self.config, self.uid, self.card, self.change = config, uid, card, change

    @discord.ui.button(label='確認', style=discord.ButtonStyle.success)
    async def confirm(self, ctx, button):
        await ctx.response.defer()
        message = await change_points(ctx, self.config, self.uid, self.card, **self.change)
        if 'grant' not in self.change and not self.change.get('refund'):
            try:
                await show(ctx, message)
            except (ValueError, PyMongoError):
                await ctx.edit_original_response(content=message, view=None, embed=None)
        else:
            await ctx.edit_original_response(content=message, view=None, embed=None)
        self.stop()

    @discord.ui.button(label='取消')
    async def cancel(self, ctx, button):
        await ctx.response.edit_message(content='已取消，點數不變。', view=None, embed=None)
        self.stop()


class ChooseStat(discord.ui.Select):
    def __init__(self, config, uid, card, refund):
        self.config, self.uid, self.card, self.refund = config, uid, card, refund
        options = []
        for stat, base, value in zip(config['stats'], card['values'], totals(card)):
            if refund and value == base:
                continue
            if not refund and config.get('cap') is not None and value >= config['cap']:
                continue
            options.append(discord.SelectOption(label=f'{stat}　{value:+d} → {value + (-1 if refund else 1):+d}', value=stat))
        if not options:
            raise ValueError('所有屬性都已達升級上限。')
        super().__init__(placeholder='退回 1 點至玩家可用點數' if refund else '選擇要提升的屬性', options=options)

    async def callback(self, ctx):
        stat = self.values[0]
        old = totals(self.card)[self.config['stats'].index(stat)]
        diff = -1 if self.refund else 1
        text = f"{self.card['name']} ｜ {stat}　{old:+d} → {old+diff:+d}，確認後剩餘 {self.card.get('points',0)-diff} 點。"
        await ctx.response.edit_message(content=text, embed=None,
            view=ConfirmPoint(self.config, self.uid, self.card, stat=stat, refund=self.refund))


class GrantForm(discord.ui.Modal, title='調整未使用的升級點'):
    amount = discord.ui.TextInput(label='發放填正數，收回填負數', placeholder='例如 2 或 -1', max_length=3)

    def __init__(self, config, uid, card):
        super().__init__(timeout=180)
        self.config, self.uid, self.card = config, uid, card

    async def on_submit(self, ctx):
        raw = self.amount.value.strip()
        if not re.fullmatch(r'[+-]?[1-9][0-9]?', raw):
            await ctx.response.send_message('請輸入 1～99 或 -1～-99。', ephemeral=True)
            return
        value = int(raw)
        before = self.card.get('points',0)
        if before + value < 0:
            await ctx.response.send_message(f'最多可收回 {before} 點。', ephemeral=True)
            return
        await ctx.response.edit_message(content=f"{self.card['name']} ｜ 可用點數 {before} → {before+value}，確定調整嗎？",
            embed=None, view=ConfirmPoint(self.config, self.uid, self.card, grant=value))


class ManagePoints(PointsView):
    def __init__(self, config, uid, card):
        super().__init__(timeout=300)
        self.config, self.uid, self.card = config, uid, card
        if any(card.get('bonus', [])):
            self.add_item(ChooseStat(config, uid, card, True))

    @discord.ui.button(label='發放／收回點數', style=discord.ButtonStyle.primary)
    async def grant(self, ctx, button):
        check_gm(ctx)
        await ctx.response.send_modal(GrantForm(self.config, self.uid, self.card))


class ChoosePlayer(discord.ui.UserSelect):
    def __init__(self, config):
        super().__init__(placeholder='選擇一位玩家')
        self.config = config

    async def callback(self, ctx):
        check_gm(ctx)
        await ctx.response.defer()
        player = self.values[0]
        card = await get_card(ctx, self.config, player.id)
        if not card:
            raise ValueError('這位玩家尚未在本頻道建立角色。')
        await ctx.edit_original_response(content=f'管理 {player.display_name} 的升級點', embed=overview(self.config, card),
            view=ManagePoints(self.config, player.id, card))


def edit_move(config, name, stat, outcomes):
    name, stat = label(name), stat.strip()
    moves = [m for m in config['moves'] if m['name'] != name]
    if stat == '刪除':
        if len(moves) == len(config['moves']):
            raise ValueError('找不到這個動作。')
        return moves
    if stat not in config['stats'] or name in config['stats']:
        raise ValueError('請使用已設定的屬性，且動作名稱不能與屬性同名。')
    if len(moves) >= 25:
        raise ValueError('每個頻道最多 25 個動作。')
    if len(outcomes) != 3 or not all(v.strip() for v in outcomes):
        raise ValueError('請填完 10+、7～9、6- 三段結果。')
    return moves + [dict(name=name, stat=stat, outcomes=[v.strip() for v in outcomes])]


def resolve(config, card, action, roller):
    if not card:
        raise ValueError('請先用 `.pbta` 開啟面板，設定自己的角色。')
    move = next((m for m in config['moves'] if m['name'] == action), None)
    stat = move['stat'] if move else action
    if stat not in config['stats']:
        raise ValueError('找不到這個屬性或動作。用 `.pbta` 查看本頻道的設定。')
    mod = totals(card)[config['stats'].index(stat)]
    a, b, _, total, result = roller(f'2d6{mod:+d}')
    tier = 0 if total >= 10 else 1 if total >= 7 else 2
    title = f"{card['name']} ｜ {action}"
    text = f"{stat} {mod:+d}　🎲 [{a}, {b}] {mod:+d} ＝ **{total}**"
    if move:
        text += f"\n**{('10+', '7～9', '6-')[tier]}**　{move['outcomes'][tier]}"
    else:
        text += f'\n**{result}**'
    return discord.Embed(title=title, description=text, color=(0x288666, 0xC78323, 0xAD5151)[tier])


def scope(ctx):
    return f'{ctx.guild.id}:{ctx.channel.id}'


def profile_id(ctx, config, uid):
    return json.dumps([scope(ctx), str(uid), config['name'], config['stats'], sorted(config['pool']),
                       config['templates']], ensure_ascii=False, sort_keys=True)


def database(ctx):
    if ctx.client.party_client is None:
        raise ValueError('目前無法連接 PbtA 資料庫。')
    return ctx.client.party_client['dicebot_db']


async def rulebook(ctx):
    return await asyncio.to_thread(database(ctx).pbta_rules.find_one, {'_id': scope(ctx)})


async def get_card(ctx, config, uid):
    return await asyncio.to_thread(database(ctx).pbta_characters.find_one,
                                   {'_id': profile_id(ctx, config, uid)})


def check_gm(ctx):
    if not ctx.client.pbta_is_gm(ctx.guild.id, ctx.channel.id, ctx.user.id):
        raise ValueError('只有本頻道的 GM 可以修改規則。首次登記請使用 `.drgm addgm`。')


async def save_config(ctx, old, data):
    check_gm(ctx)
    data.update(_id=scope(ctx), revision=uuid4().hex)
    db = database(ctx).pbta_rules
    if old is None:
        result = await asyncio.to_thread(db.update_one, {'_id':scope(ctx)}, {'$setOnInsert':data}, upsert=True)
        ok = result.upserted_id is not None
    else:
        result = await asyncio.to_thread(db.replace_one, {'_id':scope(ctx), 'revision':old['revision']}, data)
        ok = result.matched_count
    if not ok:
        raise ValueError('規則剛被更新，請重新開啟面板。')


async def roll(ctx, action, uid, config=None):
    config = config or await rulebook(ctx)
    if not config:
        raise ValueError('請由本頻道 GM 用 `.pbta` 設定規則。手動檢定仍可用 `.p 2d6+1`。')
    card = await get_card(ctx, config, uid)
    embed = resolve(config, card, action, ctx.client.pbta_roller)
    actor = ctx.user if hasattr(ctx, 'user') else ctx.author
    embed.set_footer(text=f"{actor.display_name} ｜ {config['name']}")
    return embed


async def text_roll(message, action, client):
    try:
        ctx = SimpleNamespace(client=client, guild=message.guild, channel=message.channel, author=message.author)
        embed = await roll(ctx, action, message.author.id)
    except ValueError as exc:
        await message.channel.send(str(exc))
        return
    except PyMongoError:
        await message.channel.send('資料庫暫時無法連線，請稍後再試。')
        return
    await message.channel.send(embed=embed, allowed_mentions=discord.AllowedMentions.none())


def overview(config, card):
    if not config:
        return discord.Embed(title='PbtA ｜ 尚未設定', description='請本頻道 GM 按「設定規則」，填寫系統名稱、屬性和分配方式。')
    stats = '、'.join(config['stats'])
    if config['templates']:
        mode = '固定模板 ｜ ' + '、'.join(config['templates'])
    elif config['pool']:
        mode = '自由排列 ｜ ' + ' '.join(map(str,config['pool']))
    else:
        mode = '自由填寫'
    embed = discord.Embed(title=config['name'], description=f'屬性順序 ｜ {stats}\n{mode}', color=0x476774)
    if card:
        values = '　'.join(f'{s} {v:+d}' for s,v in zip(config['stats'],totals(card)))
        embed.add_field(name=card['name'], value=values, inline=False)
        extra = '、'.join(f'{name} +{v}' for name,v in zip(config['stats'],card.get('bonus', [])) if v)
        cap = f"　屬性升級上限 {config['cap']:+d}" if config.get('cap') is not None else ''
        embed.add_field(name=f"可用升級點 {card.get('points',0)}{cap}", value=extra or '尚未加點', inline=False)
        if card.get('advances'):
            embed.add_field(name='最近異動',value='\n'.join(item['event'] for item in reversed(card['advances'][-3:])),inline=False)
    else:
        embed.add_field(name='尚未建立角色', value='按「設定角色」，依上方順序填數值或輸入模板名稱。', inline=False)
    embed.set_footer(text='每人一張使用中的角色卡 ｜ 選擇屬性或動作會公開擲骰')
    return embed


class Form(discord.ui.Modal):
    def __init__(self, mode, config, card=None, move=None):
        super().__init__(title=mode, timeout=600)
        self.mode, self.config, self.original = mode, config, move
        def field(name, example, default='', long=False, required=True, size=30):
            self.add_item(discord.ui.TextInput(label=name, placeholder=example[:100], default=default,
                required=required, max_length=size, style=discord.TextStyle.paragraph if long else discord.TextStyle.short))
        if mode == '設定規則':
            cfg = config or {}
            allocation = '\n'.join(k+'：'+' '.join(map(str,v)) for k,v in cfg.get('templates',{}).items())
            field('系統名稱（改名會切換動作和角色資料）', '霍格華茲 PbtA', cfg.get('name',''))
            field('屬性名稱（空格分隔）', '忠誠 狡詐 聰穎 英勇 魔法', ' '.join(cfg.get('stats',[])), size=650)
            field('數值組合／留空自由填寫／每行一組模板', '0 1 1 -1 2\n或填 學者：0 1 2 -1 1',
                  allocation or ' '.join(map(str,cfg.get('pool',[]))), True, False, 3000)
            field('單項升級上限（留空不限，不影響初始值）','例如 3',
                  str(cfg['cap']) if cfg.get('cap') is not None else '',required=False,size=3)
        elif mode == '設定角色':
            field('角色名（儲存會更新你目前的角色）','卡修斯',card['name'] if card else '')
            if config['templates']:
                field('模板名稱', '、'.join(config['templates']), card['template'] if card else '')
            else:
                field('依序填初始值，升級加成另計',' '.join(config['stats']),
                      ' '.join(map(str,card['values'])) if card else '',size=150)
        else:
            field('動作名（同名會更新）','施展魔法',move['name'] if move else '')
            field('對應屬性（移除動作請填「刪除」）','魔法',move['stat'] if move else '')
            for name, hint in [('10+','咒語完全照你的意思生效。'),('7～9','成功，但引起了旁人的注意。'),('6-','魔杖冒出火花，GM 描述後果。')]:
                field(name, hint, move['outcomes'][len(self.children)-2] if move else '', long=True, required=False, size=900)

    async def on_submit(self, ctx):
        await ctx.response.defer(ephemeral=True, thinking=True)
        try:
            args = [c.value.strip() for c in self.children]
            old = self.config
            if self.mode == '設定規則':
                check_gm(ctx)
                data = rules(*args[:3])
                data['cap'] = numbers(args[3], 1)[0] if args[3] else None
                saved = list(old.get('saved', [])) if old else []
                moves = old['moves'] if old else []
                if old and old['name'] != data['name']:
                    saved.append(dict(name=old['name'], moves=old['moves']))
                    moves = next((s['moves'] for s in saved if s['name'] == data['name']), [])
                    saved = [s for s in saved if s['name'] != data['name'] and s['moves']]
                if any(m['stat'] not in data['stats'] or m['name'] in data['stats'] for m in moves):
                    raise ValueError('部分動作與新屬性衝突，請先調整相關動作。')
                await save_config(ctx, old, dict(data, moves=moves, saved=saved))
            elif self.mode == '設定角色':
                if old != await rulebook(ctx):
                    raise ValueError('規則已變更，請重新開啟面板。')
                card = character(old,*args)
                card['version'] = uuid4().hex
                await asyncio.to_thread(database(ctx).pbta_characters.update_one,
                    {'_id':profile_id(ctx,old,ctx.user.id)}, {'$set':card}, upsert=True)
            else:
                check_gm(ctx)
                if self.original and args[0] != self.original['name']:
                    raise ValueError('修改既有動作時請保留原名。要另建動作請按「新增動作」。')
                moves = edit_move(old,args[0],args[1],args[2:])
                await save_config(ctx, old, dict(old,moves=moves))
            await show(ctx, '已儲存。')
        except (ValueError, PyMongoError) as exc:
            await ctx.edit_original_response(content=str(exc) if isinstance(exc,ValueError) else '資料庫連線失敗，請重新開啟確認。')


class ActionSelect(discord.ui.Select):
    def __init__(self, cfg, options, placeholder, row):
        super().__init__(options=options, placeholder=placeholder, row=row)
        self.revision = cfg['revision']

    async def callback(self, ctx):
        if not ctx.client.pbta_can_post(ctx):
            await ctx.response.send_message('你沒有在這裡發言的權限。', ephemeral=True)
            return
        await ctx.response.defer(ephemeral=True, thinking=True)
        try:
            config = await rulebook(ctx)
            if not config or config['revision'] != self.revision:
                raise ValueError('規則已變更，請重新開啟面板。')
            embed = await roll(ctx, self.values[0], ctx.user.id, config)
            await ctx.channel.send(embed=embed, allowed_mentions=discord.AllowedMentions.none())
            await ctx.edit_original_response(content='已將檢定結果貼到頻道。')
        except (ValueError, PyMongoError, discord.Forbidden) as exc:
            await ctx.edit_original_response(content=str(exc) if isinstance(exc,ValueError) else '無法完成檢定，請確認連線及發言權限。')


class MoveEditor(discord.ui.Select):
    def __init__(self, config):
        self.config = config
        options = [discord.SelectOption(label=m['name'], description=m['stat'], value=str(i))
                   for i, m in enumerate(config['moves'])]
        super().__init__(options=options, row=3, placeholder='GM ｜ 編輯或移除動作')

    async def callback(self, ctx):
        if not ctx.client.pbta_is_gm(ctx.guild.id, ctx.channel.id, ctx.user.id):
            await ctx.response.send_message('僅限本頻道 GM 使用。', ephemeral=True)
            return
        move = self.config['moves'][int(self.values[0])]
        await ctx.response.send_modal(Form('管理動作', self.config, move=move))


class Panel(PointsView):
    def __init__(self, config, card, gm):
        super().__init__(timeout=600)
        self.config, self.card = config, card
        if not gm or not config:
            self.remove_item(self.grant)
        if not card:
            self.remove_item(self.advance)
        if not gm:
            self.remove_item(self.setup)
            self.remove_item(self.move)
        if not config:
            self.remove_item(self.player)
            self.remove_item(self.move)
        elif card:
            self.add_item(ActionSelect(config,[discord.SelectOption(label=f'{s} {v:+d}',value=s)
                for s,v in zip(config['stats'],totals(card))], '選擇屬性，公開檢定', 1))
        if gm and config and config['moves']:
            self.add_item(MoveEditor(config))
        if card and config and config['moves']:
            self.add_item(ActionSelect(config,[discord.SelectOption(label=m['name'],description=m['stat'])
                for m in config['moves']], '選擇動作，公開檢定', 2))

    @discord.ui.button(label='升級加點', row=0, style=discord.ButtonStyle.success)
    async def advance(self, ctx, button):
        await ctx.response.defer(ephemeral=True, thinking=True)
        card = await get_card(ctx, self.config, ctx.user.id)
        if not card or not card.get('points'):
            raise ValueError('目前沒有可用升級點，請等 GM 發放。')
        view = PointsView(timeout=300)
        view.add_item(ChooseStat(self.config, ctx.user.id, card, False))
        await ctx.edit_original_response(content=f"尚有 {card['points']} 點，每次消耗 1 點提升一項屬性。",view=view)

    @discord.ui.button(label='發放點數', row=0)
    async def grant(self, ctx, button):
        check_gm(ctx)
        view = PointsView(timeout=300)
        view.add_item(ChoosePlayer(self.config))
        await ctx.response.send_message('請選擇要調整升級點的玩家。', view=view, ephemeral=True)

    @discord.ui.button(label='設定規則',row=0)
    async def setup(self, ctx, button):
        await ctx.response.send_modal(Form('設定規則', self.config))

    @discord.ui.button(label='設定角色',row=0,style=discord.ButtonStyle.primary)
    async def player(self, ctx, button):
        await ctx.response.send_modal(Form('設定角色', self.config, self.card))

    @discord.ui.button(label='新增動作',row=0)
    async def move(self, ctx, button):
        await ctx.response.send_modal(Form('管理動作', self.config))


async def show(ctx, message=None):
    config = await rulebook(ctx)
    card = await get_card(ctx,config,ctx.user.id) if config else None
    gm = ctx.client.pbta_is_gm(ctx.guild.id,ctx.channel.id,ctx.user.id)
    view = Panel(config,card,gm)
    await ctx.edit_original_response(content=message,embed=overview(config,card),view=view if view.children else None)


async def open_panel(ctx):
    await ctx.response.defer(ephemeral=True, thinking=True)
    try:
        await show(ctx)
    except (ValueError, PyMongoError):
        await ctx.edit_original_response(content='PbtA 資料庫暫時無法使用。')


class Launch(discord.ui.View):
    def __init__(self):
        super().__init__(timeout=None)

    @discord.ui.button(label='開啟 PbtA 面板', custom_id='pbta:open', style=discord.ButtonStyle.primary)
    async def launch(self, ctx, button):
        await open_panel(ctx)
