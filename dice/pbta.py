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


async def change_points(ctx, config, uid, card, *, grant=None, stat=None, refund=False, reward=None):
    """Compare-and-set the exact card version shown in the private panel."""
    if not card:
        raise ValueError('這位玩家尚未在本頻道建立角色。')
    if config != await rulebook(ctx):
        raise ValueError('規則已更新，請重新開啟面板。')
    points = card.get('points', 0)
    bonus = list(card.get('bonus', [0] * len(config['stats'])))
    if reward is not None:
        if uid != ctx.user.id or points < 1:
            raise ValueError('目前沒有可用的升級次數。')
        if not reward.strip() or len(reward) > 80 or '@' in reward:
            raise ValueError('請選擇規則允許的獎勵。')
        points -= 1
        event = '取得「' + reward + '」'
    elif grant is not None:
        check_gm(ctx)
        if not grant or abs(grant) > 99 or points + grant < 0:
            raise ValueError('每次可修正 1～99 次，不能扣除已用掉的次數。')
        points += grant
        event = f'GM 修正升級次數 {grant:+d}'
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
                raise ValueError('只能使用自己尚未用掉的升級次數。')
            if config.get('cap') is not None and totals(card)[i] >= config['cap']:
                raise ValueError('這項屬性已達上限，未扣除升級次數。')
            points -= 1
            bonus[i] += 1
            event = f'{stat} +1（目前 {card["values"][i]+bonus[i]:+d}）'
    key = profile_id(ctx, config, uid)
    if key != card['_id']:
        raise ValueError('角色不符，請重新選擇。')
    query = {'_id': key, 'version': card.get('version')}
    changes = {'points': points, 'bonus': bonus, 'version': uuid4().hex}
    entry = {'by': str(ctx.user.id), 'event': event, 'remaining': points}
    push = {'advances': {'$each': [entry], '$slice': -30}}
    if reward is not None:
        push['rewards'] = reward
    result = await asyncio.to_thread(database(ctx).pbta_characters.update_one, query,
        {'$set': changes, '$push': push})
    if not result.matched_count:
        raise ValueError('角色已更新，這次未更動升級次數。請重新開啟面板。')
    return f"{card['name']} ｜ {event}，剩餘 {points} 次升級。"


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
        await ctx.response.edit_message(content='已取消，升級次數不變。', view=None, embed=None)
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
        super().__init__(placeholder='取消一次屬性加成，退回 1 次升級' if refund else '選擇要提升的屬性', options=options)

    async def callback(self, ctx):
        stat = self.values[0]
        old = totals(self.card)[self.config['stats'].index(stat)]
        diff = -1 if self.refund else 1
        text = f"{self.card['name']} ｜ {stat}　{old:+d} → {old+diff:+d}，確認後剩餘 {self.card.get('points',0)-diff} 次升級。"
        await ctx.response.edit_message(content=text, embed=None,
            view=ConfirmPoint(self.config, self.uid, self.card, stat=stat, refund=self.refund))


class GrantForm(discord.ui.Modal, title='修正可用升級次數'):
    amount = discord.ui.TextInput(label='增加填正數，減少填負數', placeholder='例如 2 或 -1', max_length=3)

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
            await ctx.response.send_message(f'最多可扣除 {before} 次。', ephemeral=True)
            return
        await ctx.response.edit_message(content=f"{self.card['name']} ｜ 可用次數 {before} → {before+value}，確定調整嗎？",
            embed=None, view=ConfirmPoint(self.config, self.uid, self.card, grant=value))


class ManagePoints(PointsView):
    def __init__(self, config, uid, card):
        super().__init__(timeout=300)
        self.config, self.uid, self.card = config, uid, card
        if any(card.get('bonus', [])):
            self.add_item(ChooseStat(config, uid, card, True))

    @discord.ui.button(label='修正升級次數', style=discord.ButtonStyle.primary)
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
        await ctx.edit_original_response(content=f'管理 {player.display_name} 的升級次數', embed=overview(self.config, card),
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
    return discord.Embed(title=title, description=text, color=(0x288666, 0xC78323, 0xAD5151)[tier]), tier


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


async def record_failure(ctx, cfg, uid, card):
    """One credit per Discord message/interaction. Retry competing updates without rerolling."""
    db = database(ctx).pbta_characters
    source = str(ctx.id)
    threshold = cfg.get('threshold', 0)
    if not threshold:
        return '未啟用失敗補償。'
    for _ in range(6):
        if source in card.get('credited', []):
            return '這次檢定已記錄，不重複累積。'
        gained, rest = divmod(card.get('xp', 0) + 1, threshold)
        patch = {'$set': {'xp': rest, 'version': uuid4().hex},
                 '$push': {'credited': {'$each': [source], '$slice': -100}}}
        if gained:
            patch['$inc'] = {'points': gained}
        result = await asyncio.to_thread(db.update_one,
            {'_id':card['_id'], 'version':card.get('version')}, patch)
        if result.matched_count:
            if gained:
                return (f'補償 +1，已達 {threshold} 點！可升級 {card.get("points", 0)+gained} 次。'
                        f'用 `.pbta` 選擇升級獎勵。剩餘補償 {rest} 點。')
            return f'補償 +1　{rest}/{threshold}，再累積 {threshold-rest} 點即可升級。'
        card = await get_card(ctx, cfg, uid)
        if not card:
            break
    raise ValueError('角色資料正在更新，請核對本次補償紀錄。')


async def roll(ctx, action, uid, config=None):
    config = config or await rulebook(ctx)
    if not config:
        raise ValueError('請由本頻道 GM 用 `.pbta` 設定規則。手動檢定仍可用 `.p 2d6+1`。')
    card = await get_card(ctx, config, uid)
    embed, tier = resolve(config, card, action, ctx.client.pbta_roller)
    if tier == 2 and config.get('threshold'):
        try:
            progress = await record_failure(ctx, config, uid, card)
        except (PyMongoError, ValueError):
            progress = '無法確認補償紀錄，請查看角色面板，勿重擲。'
        embed.add_field(name='升級進度', value=progress, inline=False)
    actor = ctx.user if hasattr(ctx, 'user') else ctx.author
    embed.set_footer(text=f"{actor.display_name} ｜ {config['name']}")
    return embed


async def text_roll(message, action, client):
    try:
        ctx = SimpleNamespace(id=message.id, client=client, guild=message.guild, channel=message.channel, author=message.author)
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
    limit = config.get('threshold')
    embed.description += f'\n失敗補償 ｜ 每 {limit} 點可升級一次' if limit else '\n失敗補償 ｜ 未啟用，GM 可按「升級規則」設定'
    if card:
        values = '　'.join(f'{s} {v:+d}' for s,v in zip(config['stats'],totals(card)))
        embed.add_field(name=card['name'], value=values, inline=False)
        extra = '、'.join(f'{name} +{v}' for name,v in zip(config['stats'],card.get('bonus', [])) if v)
        cap = f"　屬性升級上限 {config['cap']:+d}" if config.get('cap') is not None else ''
        embed.add_field(name=f"可升級 {card.get('points',0)} 次{cap}", value=extra or '尚未加點', inline=False)
        threshold = config.get('threshold', 0)
        progress = f"{card.get('xp', 0)}/{threshold}" if threshold else f"暫停累積，保留 {card.get('xp',0)} 點"
        embed.add_field(name='補償點數', value=progress, inline=False)
        if card.get('rewards'):
            embed.add_field(name='已取得獎勵（最近 8 項）',value='、'.join(card['rewards'][-8:]), inline=False)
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
                stats = config['stats']
                order = '、'.join(stats)
                title = f'{order}｜初始值只填數字，用空格隔開（升級另計）'
                if len(title.encode('utf-16-le')) > 90:
                    title = f'依面板順序填 {len(stats)} 個整數（空格分隔，升級另計）'
                example = config['pool'] or ([2, 1, 0, -1, 1] * 4)[:len(stats)]
                field(title, ' '.join(map(str, example)),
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
                progress = old or {}
                if old and old['name'] != data['name']:
                    progress = next((s for s in saved if s['name'] == data['name']), {})
                    saved.append(dict(name=old['name'], moves=old['moves'], threshold=old.get('threshold',0), rewards=old.get('rewards',[])))
                    moves = next((s['moves'] for s in saved if s['name'] == data['name']), [])
                    saved = [s for s in saved if s['name'] != data['name'] and (s['moves'] or s.get('threshold') or s.get('rewards'))]
                data.update(threshold=progress.get('threshold',0),rewards=progress.get('rewards',[]))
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


class ProgressRules(discord.ui.Modal, title='設定失敗補償與升級'):
    def __init__(self, cfg):
        super().__init__(timeout=600)
        self.cfg = cfg
        self.add_item(discord.ui.TextInput(label='幾點升級一次？留空暫停累積', placeholder='請填 1～999',
            default=str(cfg.get('threshold') or ''), max_length=3, required=False))
        self.add_item(discord.ui.TextInput(label='升級獎勵，每行一項（另有屬性 +1 和自由填寫）',
            style=discord.TextStyle.paragraph, default='\n'.join(cfg.get('rewards', [])),
            placeholder='學會一個新動作\n獲得一件魔法物品', max_length=2100, required=False))

    async def on_submit(self, ctx):
        await ctx.response.defer(ephemeral=True, thinking=True)
        try:
            check_gm(ctx)
            raw, items = (field.value.strip() for field in self.children)
            if raw and not re.fullmatch('[1-9][0-9]{0,2}', raw):
                raise ValueError('門檻請填 1～999 的整數，留空可暫停累積。')
            rewards = list(dict.fromkeys(line.strip() for line in items.splitlines() if line.strip()))
            if len(rewards) > 25 or any(len(item)>80 or '@' in item for item in rewards):
                raise ValueError('最多 25 項，每項限 80 字，不可含 @。')
            await save_config(ctx, self.cfg, dict(self.cfg, threshold=int(raw or 0), rewards=rewards))
            await show(ctx, '升級規則已儲存。' if raw else '已暫停累積，既有進度保留。')
        except (ValueError, PyMongoError) as exc:
            await ctx.edit_original_response(content=str(exc) if isinstance(exc, ValueError) else '無法儲存，請重新確認。')


async def preview_reward(ctx, cfg, card, text):
    await ctx.response.edit_message(content=f"花費 1 次升級取得「{discord.utils.escape_markdown(text)}」？"
        f"確認後剩餘 {card['points']-1} 次。文字獎勵只做紀錄。",
        view=ConfirmPoint(cfg, ctx.user.id, card, reward=text), allowed_mentions=discord.AllowedMentions.none())


class CustomReward(discord.ui.Modal, title='自由填寫升級內容'):
    text = discord.ui.TextInput(label='這次升級獲得什麼？', placeholder='例如：學會新動作「無聲施咒」', max_length=80)

    def __init__(self, cfg, card):
        super().__init__(timeout=300)
        self.cfg, self.card = cfg, card

    async def on_submit(self, ctx):
        value = self.text.value.strip()
        if not value or '@' in value:
            await ctx.response.send_message('請填入獎勵內容，不可含 @。', ephemeral=True)
            return
        await preview_reward(ctx, self.cfg, self.card, value)


class RewardSelect(discord.ui.Select):
    def __init__(self, cfg, card):
        self.cfg, self.card = cfg, card
        super().__init__(placeholder='選擇 GM 設定的獎勵', row=1,
                         options=[discord.SelectOption(label=v,value=str(i)) for i,v in enumerate(cfg['rewards'])])

    async def callback(self, ctx):
        await preview_reward(ctx, self.cfg, self.card, self.cfg['rewards'][int(self.values[0])])


class Upgrade(PointsView):
    def __init__(self, cfg, uid, card):
        super().__init__(timeout=300)
        self.cfg, self.card = cfg, card
        if cfg.get('cap') is None or any(v < cfg['cap'] for v in totals(card)):
            stats = ChooseStat(cfg, uid, card, False)
            stats.row = 0
            self.add_item(stats)
        if cfg.get('rewards'):
            self.add_item(RewardSelect(cfg, card))

    @discord.ui.button(label='自由填寫升級內容', row=2, style=discord.ButtonStyle.primary)
    async def custom(self, ctx, button):
        await ctx.response.send_modal(CustomReward(self.cfg, self.card))


class RewardHistory(PointsView):
    def __init__(self, rewards):
        super().__init__(timeout=300)
        self.rewards = rewards
        self.page = (len(rewards)-1)//15

    def render(self):
        start = self.page*15
        self.previous.disabled = self.page == 0
        self.next_page.disabled = start + 15 >= len(self.rewards)
        lines = [f'{n}. {discord.utils.escape_markdown(r)}' for n,r in enumerate(self.rewards[start:start+15],start+1)]
        return discord.Embed(title=f'升級獎勵 ｜ 第 {self.page+1} 頁', description='\n'.join(lines))

    @discord.ui.button(label='上一頁')
    async def previous(self, ctx, button):
        self.page = max(0, self.page-1)
        await ctx.response.edit_message(embed=self.render(),view=self)

    @discord.ui.button(label='下一頁')
    async def next_page(self, ctx, button):
        self.page = min((len(self.rewards)-1)//15,self.page+1)
        await ctx.response.edit_message(embed=self.render(),view=self)


class Panel(PointsView):
    def __init__(self, config, card, gm):
        super().__init__(timeout=600)
        self.config, self.card = config, card
        if not gm or not config:
            self.remove_item(self.grant)
            self.remove_item(self.progress)
        if not card or not card.get('rewards'):
            self.remove_item(self.history)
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

    @discord.ui.button(label='升級規則', row=4)
    async def progress(self, ctx, button):
        check_gm(ctx)
        await ctx.response.send_modal(ProgressRules(self.config))

    @discord.ui.button(label='獎勵紀錄', row=4)
    async def history(self, ctx, button):
        history = RewardHistory(self.card['rewards'])
        await ctx.response.send_message(embed=history.render(), view=history, ephemeral=True)

    @discord.ui.button(label='角色升級', row=0, style=discord.ButtonStyle.success)
    async def advance(self, ctx, button):
        await ctx.response.defer(ephemeral=True, thinking=True)
        if self.config != await rulebook(ctx):
            raise ValueError('規則已變更，請重新開啟面板。')
        card = await get_card(ctx, self.config, ctx.user.id)
        if not card or not card.get('points'):
            raise ValueError('尚未達到升級門檻。' if self.config.get('threshold') else 'GM 尚未啟用失敗補償。')
        view = Upgrade(self.config, ctx.user.id, card)
        await ctx.edit_original_response(content=f"可升級 {card['points']} 次。每次選一項，確認後才會扣除。",view=view)

    @discord.ui.button(label='修正次數', row=0)
    async def grant(self, ctx, button):
        check_gm(ctx)
        view = PointsView(timeout=300)
        view.add_item(ChoosePlayer(self.config))
        await ctx.response.send_message('請選擇要修正升級次數的玩家。', view=view, ephemeral=True)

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
