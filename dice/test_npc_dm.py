import unittest
from types import SimpleNamespace as NS
from unittest.mock import AsyncMock, Mock, patch

import discord
import mongomock
from test_play_menu import bot
import npc_sheet as ns


class PrivatePanel(unittest.IsolatedAsyncioTestCase):
    def setUp(self):
        self.user = NS(id=3, send=AsyncMock())
        self.perms = NS(view_channel=True, send_messages=True)
        self.channel = NS(id=2, name='團頻', send=AsyncMock(), permissions_for=lambda member:self.perms)
        self.guild = NS(id=1, name='伺服器', get_member=lambda uid:self.user,
                        get_channel_or_thread=lambda cid:self.channel if cid == 2 else None)
        self.msg = NS(guild=self.guild, channel=self.channel, author=self.user)
        self.origin = ns.Origin(self.guild, self.channel, self.user)
        self.gm = Mock(return_value=True)
        self.client = NS(get_guild=lambda gid:self.guild, pbta_is_gm=self.gm,
                         party_client=mongomock.MongoClient(), pbta_roller=bot.pbta_check)
        self.ctx = NS(guild=None, channel=NS(id=900,send=AsyncMock()), client=self.client,
                      user=self.user, response=NS(is_done=lambda:False, send_message=AsyncMock(),
                      defer=AsyncMock(), send_modal=AsyncMock(), edit_message=AsyncMock()),
                      followup=NS(send=AsyncMock()))

    async def test_panel(self):
        with patch.object(bot, 'is_gm', self.gm):
            await bot._dot_npc(self.msg, 'npc', 'npc')
            self.user.send.assert_awaited_once()
            view = self.user.send.await_args.kwargs['view']
            self.assertTrue(await view.interaction_check(self.ctx))
            self.assertTrue(view.to_components())
            self.channel.send.assert_not_called()
            self.gm.return_value = False
            self.assertFalse(await view.interaction_check(self.ctx))
            await bot._dot_npc(self.msg, 'npc form', 'npc form')
            self.user.send.assert_awaited_once()

    async def test_closed_dm(self):
        self.user.send.side_effect = discord.Forbidden(NS(status=403,reason='closed'), 'closed')
        with patch.object(bot, 'is_gm', self.gm):
            await bot._dot_npc(self.msg, 'npc', 'npc')
        self.channel.send.assert_awaited_once_with(bot.NPC_DM_ERROR)

    async def test_roll_destination(self):
        roll = AsyncMock(return_value='結果')
        view = ns.RollChoice(self.origin, roll)
        await view.run(self.ctx, False)
        self.channel.send.assert_not_called()
        self.assertIn('暗骰', self.ctx.followup.send.await_args.args[0])
        await view.run(self.ctx, True)
        self.channel.send.assert_awaited_once()
        self.assertEqual(self.channel.send.await_args.args[0], '結果')
        self.ctx.channel.send.assert_not_called()
        self.perms.send_messages = False
        await view.run(self.ctx, True)
        self.gm.return_value = False
        await view.run(self.ctx, False)
        self.assertEqual(roll.await_count, 2)
        self.gm.assert_called_with(1,2,3)

    async def test_coc(self):
        card = {'skills': {'鬥毆':55}}
        with patch.object(bot.npc_card_manager, 'get', return_value=card), patch.object(
                bot, 'get_effective_range', return_value=([1,1],[100,100])) as rules:
            view = bot.NpcPagedSelectView('cc',1,3,['甲'],self.origin)
            await view.handle_select(self.ctx, '甲')
            skills = self.ctx.response.edit_message.await_args.kwargs['view']
            menu = skills.children[0]
            menu._values = ['0']
            await menu.callback(self.ctx)
            choice = self.ctx.response.send_message.await_args.kwargs['view']
            self.assertEqual(len(choice.to_components()),2)
            choice.change_bonus._values = ['2']
            await choice.change_bonus.callback(self.ctx)
            self.assertEqual(choice.bonus, 2)
            await choice.run(self.ctx, False)
            self.assertIn('鬥毆', self.ctx.followup.send.await_args.args[0])
            rules.assert_called_with(self.origin)
            card['skills']['鬥毆'] = 60
            await choice.run(self.ctx, True)
            self.channel.send.assert_not_called()

    async def test_hp(self):
        with patch.object(bot.npc_card_manager,'adjust_hp',return_value=(11,9)) as hp:
            form = bot.NpcHealth(self.origin,'甲')
            form.change._value = '-2'
            await form.on_submit(self.ctx)
            hp.assert_called_once_with(1,'甲',-2,True)
            self.channel.send.assert_not_called()

    async def test_sheet(self):
        cards = [{'name':'乙','values':[1,2,3,4,5]}]
        ctx = ns.bind(self.ctx, self.origin)
        with patch.object(ns, 'download', AsyncMock(return_value=cards)):
            await ns.start(self.ctx,'bind',self.origin)
            modal = self.ctx.response.send_modal.await_args.kwargs.get('modal') or self.ctx.response.send_modal.await_args.args[0]
            modal.url._value = 'https://docs.google.com/spreadsheets/d/1234567890123456'
            await modal.on_submit(self.ctx)
            doc = await ns.current(ctx)
            self.assertEqual(doc['_id'],'1:2')
            picker = ns.Picker(doc,0,0,self.origin)
            await picker.children[1].callback(self.ctx)
            view = self.ctx.response.send_message.await_args.kwargs['view']
            self.channel.send.assert_not_called()
            await view.run(self.ctx,True)
            self.assertIn('乙｜忠誠',self.channel.send.await_args.args[0])
            await ns.sync(ctx,'new',1)
            await view.run(self.ctx,True)
            self.channel.send.assert_awaited_once()

    async def test_private_card_and_wrong_user(self):
        with patch.object(bot,'is_gm',self.gm), patch.object(bot.npc_card_manager,'list_names',return_value=['甲']):
            await bot._dot_npc(self.msg,'npc list','npc list')
            self.user.send.assert_awaited_once()
            self.channel.send.assert_not_called()
        self.ctx.user = NS(id=4)
        view = ns.RollChoice(self.origin, AsyncMock())
        await view.run(self.ctx, True)
        view.roll.assert_not_called()
        self.channel.send.assert_not_called()

    async def test_other_channel_missing(self):
        view = ns.RollChoice(self.origin, AsyncMock())
        self.guild.get_channel_or_thread = lambda cid:None
        await view.run(self.ctx,True)
        view.roll.assert_not_called()
        self.ctx.channel.send.assert_not_called()
        self.channel.send.assert_not_called()
