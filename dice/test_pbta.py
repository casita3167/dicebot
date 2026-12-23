import unittest
from types import SimpleNamespace as NS
from unittest.mock import AsyncMock, patch

import mongomock
import pbta
from test_play_menu import bot, interaction


class TestPbtA(unittest.IsolatedAsyncioTestCase):
    async def asyncSetUp(self):
        self.ctx = interaction(12)
        self.ctx.user.bot = False
        self.ctx.response.defer = AsyncMock()
        self.ctx.edit_original_response = AsyncMock()
        self.ctx.channel.send = AsyncMock()
        self.ctx.client = bot.bot
        for key, value in [('party_client',mongomock.MongoClient()), ('pbta_is_gm', lambda g,c,u:u==12),
                           ('pbta_roller',bot.pbta_check), ('pbta_can_post',bot.can_post)]:
            p = patch.object(bot.bot,key,value,create=True)
            p.start()
            self.addCleanup(p.stop)
        await self.submit('設定規則','霍格華茲','忠誠 狡詐 聰穎 英勇 魔法','0 1 1 -1 2')
        self.cfg = await pbta.rulebook(self.ctx)
        self.assertTrue(self.cfg)

    async def submit(self,mode,*args):
        form = pbta.Form(mode,await pbta.rulebook(self.ctx))
        for field,value in zip(form.children,args):
            field._value = value
        await form.on_submit(self.ctx)
        return self.ctx.edit_original_response.await_args.kwargs

    async def message(self,content):
        c=self.ctx
        await bot.on_message(NS(author=c.user,guild=c.guild,channel=c.channel,content=content))
        return c.channel.send.await_args

    async def test_pool(self):
        with self.assertRaises(ValueError):
            pbta.character(self.cfg,'甲','2 2 -1 0 1')
        await self.submit('設定角色','卡修斯','1 2 1 -1 0')
        card=await pbta.get_card(self.ctx,self.cfg,12)
        self.assertEqual(card['values'],[1,2,1,-1,0])
        self.assertIsNone(await pbta.get_card(self.ctx,self.cfg,99))
        self.ctx.channel.id=44
        self.assertIsNone(await pbta.rulebook(self.ctx))
        self.assertIsNone(await pbta.get_card(self.ctx,self.cfg,12))

    async def test_moves(self):
        await self.submit('設定角色','卡修斯','1 2 1 -1 0')
        await self.submit('管理動作','施展魔法','魔法','成功生效','需要代價','意外發生')
        for a,b,outcome in [(5,5,'成功生效'),(4,5,'需要代價'),(3,4,'需要代價'),(3,3,'意外發生')]:
            with patch.object(bot.random,'randint',side_effect=[a,b]):
                embed=(await self.message('.p 施展魔法')).kwargs['embed']
                self.assertIn(outcome,embed.description)
                self.assertIn('卡修斯',embed.title)
        with patch.object(bot.random,'randint',side_effect=[4,4]):
            embed=(await self.message('.p 狡詐')).kwargs['embed']
            self.assertIn('**10**',embed.description)
        await self.submit('管理動作','施展魔法','刪除','','','')
        self.assertEqual((await pbta.rulebook(self.ctx))['moves'],[])

    async def test_permissions(self):
        self.ctx.user.id=33
        for mode,args in [('設定規則',['新系統','魔法','']),('管理動作',['飛行','魔法','a','b','c'])]:
            reply=await self.submit(mode,*args)
            self.assertIn('GM',reply['content'])
        self.assertEqual(await pbta.rulebook(self.ctx),self.cfg)
        self.assertIn('設定自己的角色',(await self.message('.p 魔法')).args[0])

    async def test_templates(self):
        await self.submit('設定規則','自訂','甲 乙','輔助：-1 2\n戰士：2 -1')
        await self.submit('設定角色','玩家','輔助')
        cfg=await pbta.rulebook(self.ctx)
        self.assertEqual((await pbta.get_card(self.ctx,cfg,12))['values'],[-1,2])
        with self.assertRaises(ValueError):
            pbta.character(cfg,'玩家','2 1')
        free=pbta.rules('自由','甲 乙','')
        self.assertEqual(pbta.character(free,'玩家','+2 -1')['values'],[2,-1])

    async def test_legacy(self):
        self.assertTrue((await self.message('.pbta')).kwargs['view'].is_persistent())
        for text in ('.p','.p 2d6+2 MOVE','.pbta 2d6-1'):
            self.assertIn('判定結果',(await self.message(text)).kwargs['embed'].description)

    async def test_conflict(self):
        await self.submit('管理動作','衝刺','英勇','a','b','c')
        with self.assertRaises(ValueError):
            await pbta.save_config(self.ctx,self.cfg,dict(self.cfg))
        self.assertEqual(len((await pbta.rulebook(self.ctx))['moves']),1)

    async def test_switch_and_edit(self):
        await self.submit('管理動作','飛行','英勇','a','b','c')
        await self.submit('設定規則','其他','力量 敏捷','')
        self.assertEqual((await pbta.rulebook(self.ctx))['moves'],[])
        reply=await self.submit('設定規則','霍格華茲','忠誠 狡詐 聰穎 英勇 魔法','0 1 1 -1 2')
        editor=next(x for x in reply['view'].children if isinstance(x,pbta.MoveEditor))
        editor._values=['0']
        self.ctx.response.send_modal=AsyncMock()
        await editor.callback(self.ctx)
        modal=self.ctx.response.send_modal.await_args.args[0]
        self.assertEqual([i.default for i in modal.children],['飛行','英勇','a','b','c'])
