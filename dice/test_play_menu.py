"""Run from dice/ with python -m unittest test_play_menu in an isolated checkout."""
import unittest
from types import SimpleNamespace as NS
from unittest.mock import AsyncMock, patch
import os
from pathlib import Path
from contextlib import chdir
from tempfile import TemporaryDirectory


with TemporaryDirectory() as scratch, chdir(scratch), patch.dict(os.environ, MONGO_URI=""):
    import dice_bot as bot


def interaction(uid):
    user = NS(id=uid, display_name=f'玩家{uid}', display_avatar=NS(url='https://example.org/a'))
    result = NS(jump_url='https://discord.com/channels/1/2/3', edit=AsyncMock())
    return NS(guild=NS(id=1), channel=NS(id=2), user=user, permissions=NS(send_messages=True),
              response=NS(send_message=AsyncMock()), original_response=AsyncMock(return_value=result))


async def submit(kind, fields, uid=3):
    ctx = interaction(uid)
    form = bot.QuickRoll(kind)
    for field, value in zip(form.children, fields):
        field._value = value
    await form.on_submit(ctx)
    return ctx


class PlayTests(unittest.IsolatedAsyncioTestCase):
    def test_menu(self):
        for text in ('<@42>', '<@!42>', '骰娘選單', '.選單', '.MENU'):
            self.assertTrue(bot.menu_request(text, 42))
        for text in ('<@41>', '<@42> 聊天', '.cc 偵查 <@42>'):
            self.assertFalse(bot.menu_request(text, 42))
        for view in (bot.HelpView(), bot.PlayMenu()):
            self.assertTrue(view.is_persistent())
            self.assertLessEqual(len(view.to_components()), 5)

    def test_search(self):
        with patch.object(bot, "HELP_FILE", Path(__file__).with_name("help.md")):
            bot.reload_help_sections()
        for query, expected in [('先攻', '.init'), ('暗骰', 'dr '), ('理智', '.sc'), ('SAN', '.sc')]:
            self.assertIn(expected, bot.search_guide(query))
        with patch.object(bot, 'HELP_SECTIONS', {'說明': ('', '特殊測試 .foo')}):
            self.assertIn('.foo', bot.search_guide('特殊測試'))

    async def test_invalid(self):
        for kind, fields in [('san', ['0', '1d0', '']), ('dice', ['999', '6', '']),
                             ('skill', ['偵查', '70', '4'])]:
            ctx = await submit(kind, fields)
            self.assertTrue(ctx.response.send_message.await_args.kwargs['ephemeral'])
            ctx.original_response.assert_not_awaited()

    async def test_dice(self):
        ctx = await submit('dice', ['2', '6', '3'])
        result = ctx.original_response.return_value.edit.await_args.kwargs['embed']
        self.assertIn('2d6+3', result.description.lower())

    async def test_skill(self):
        ctx = await submit('skill', ['偵查', '60', '-1'])
        result = ctx.original_response.return_value.edit.await_args.kwargs['embed']
        self.assertIn('偵查', result.description)
        self.assertIn('懲罰骰', result.title)

    async def test_san(self):
        with patch.object(bot.pc_card_manager, 'save_card') as save, \
             patch.object(bot.pc_active_manager, 'get_active', return_value='A') as active, \
             patch.object(bot.pc_card_manager, 'get_card', return_value={'san_cur': 55}), \
             patch.object(bot.growth_manager, 'is_active', return_value=False):
            await submit('san', ['1', '1', '55'])
            save.assert_not_called()
            active.assert_not_called()
            await submit('san', ['1', '1', ''], uid=9)
            save.assert_called_once_with(1, 9, 'A', {'san_cur': 54})
            active.assert_called_once_with(1, 2, 9)

    async def test_commands(self):
        tree = bot.bot.tree
        commands = {c.name: c.to_dict(tree) for c in tree.get_commands()}
        self.assertEqual(set(commands), {'選單','常用技能','角色卡','擲骰','檢定','理智','查指令','gm','隨機','約團','每日塔羅','每日占卜','pbta'})
        self.assertTrue(commands['檢定']['options'][0]['autocomplete'])
        self.assertTrue(all(c.guild_only for c in tree.get_commands()))
        with patch.object(tree, 'fetch_commands', AsyncMock(return_value=[])), \
             patch.object(tree, 'sync', AsyncMock()) as sync, \
             patch.object(bot.bot, '_play_synced', False, create=True):
            await bot.sync_play_commands()
            await bot.sync_play_commands()
            sync.assert_awaited_once()

    async def test_gm_permissions(self):
        ctx = interaction(7)
        with patch.object(bot, 'is_gm', return_value=False):
            await bot.show_gm(ctx)
            self.assertNotIn('view', ctx.response.send_message.await_args.kwargs)
            self.assertFalse(await bot.GMTools().interaction_check(ctx))
        with patch.object(bot, 'is_gm', return_value=True):
            await bot.show_gm(ctx)
            self.assertIsInstance(ctx.response.send_message.await_args.kwargs['view'], bot.GMTools)
            self.assertTrue(ctx.response.send_message.await_args.kwargs['ephemeral'])

    async def test_autocomplete(self):
        ctx = interaction(42)
        skills = [('技能'+str(i), 35) for i in range(50)] + [('偵查', 70)]
        with patch.object(bot.pc_active_manager, 'get_active', return_value='A') as active, \
             patch.object(bot.pc_card_manager, 'get_card', return_value={'skills':skills}) as get:
            self.assertEqual(len(await bot.suggest_skills(ctx, '')), 25)
            self.assertEqual((await bot.suggest_skills(ctx, '偵'))[0].value, '偵查')
            active.assert_called_with(1, 2, 42)
            get.assert_called_with(1, 42, 'A')
            await bot.show_skills(ctx)
            view = ctx.response.send_message.await_args.kwargs['view']
            self.assertEqual(len(view.children), 15)
            self.assertEqual(view.children[0].name, '偵查')
            await view.children[0].callback(ctx)
            self.assertIn('偵查', ctx.original_response.return_value.edit.await_args.kwargs['embed'].description)

    async def test_changed_card(self):
        ctx = interaction(4)
        with patch.object(bot, 'active_skills', return_value=('B', {'偵查':70})):
            await bot.SkillButton('A', '偵查', 70).callback(ctx)
            ctx.original_response.assert_not_awaited()
            self.assertTrue(ctx.response.send_message.await_args.kwargs['ephemeral'])

    async def test_read_only(self):
        ctx = interaction(7)
        ctx.permissions.send_messages = False
        await bot.run_quick(ctx, 'san', ['1','1',''])
        ctx.original_response.assert_not_awaited()
        self.assertTrue(ctx.response.send_message.await_args.kwargs['ephemeral'])

    async def test_direct_draw(self):
        for text, expected in [('隨機 1 5 7 3 9', ['1','5','7','3','9']),
                               ('隨機 小花 小明 小白', ['小花','小明','小白']),
                               ('.隨機　01，02、03, 04\n04', ['01','02','03','04','04'])]:
            ctx = interaction(3)
            ctx.user.bot = False
            ctx.channel.send = AsyncMock()
            with patch.object(bot.random, 'choice', return_value=expected[-1]) as pick:
                await bot.on_message(NS(author=ctx.user, guild=ctx.guild, channel=ctx.channel, content=text))
                pick.assert_called_once_with(expected)
                self.assertEqual(ctx.channel.send.await_args.kwargs['embed'].description, expected[-1])

    async def test_draw_inputs(self):
        for raw in ('', '小花', ' ， 、 '):
            ctx = interaction(1)
            with patch.object(bot.random, 'choice') as pick:
                await bot.draw_interaction(ctx, raw)
                pick.assert_not_called()
                self.assertTrue(ctx.response.send_message.await_args.kwargs['ephemeral'])
        ctx = interaction(2)
        form = bot.DrawForm()
        form.options._value = '小花 小明'
        await form.on_submit(ctx)
        self.assertFalse(ctx.response.send_message.await_args.kwargs['ephemeral'])
        self.assertIn(ctx.response.send_message.await_args.kwargs['embed'].description, ['小花','小明'])

    async def test_normal_chat(self):
        ctx = interaction(3)
        ctx.user.bot = False
        ctx.channel.send = AsyncMock()
        with patch.object(bot.bot, 'process_commands', AsyncMock()):
            for text in ('隨機應變', '今天隨機抽人', '約團', '今天想約團嗎？', '約團 明天'):
                await bot.on_message(NS(author=ctx.user, guild=ctx.guild, channel=ctx.channel, content=text))
        ctx.channel.send.assert_not_awaited()

    async def test_party_text_requires_dot(self):
        ctx = interaction(3)
        ctx.user.bot = False
        ctx.channel.send = AsyncMock()
        await bot.on_message(NS(author=ctx.user, guild=ctx.guild, channel=ctx.channel, content='.約團'))
        ctx.channel.send.assert_awaited_once()
        self.assertIsInstance(ctx.channel.send.await_args.kwargs['view'], bot.party_poll.Launch)
