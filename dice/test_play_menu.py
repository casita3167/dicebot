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
