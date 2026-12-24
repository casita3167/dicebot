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
        self.ctx.id = getattr(self.ctx, "id", 0) + 1
        await bot.on_message(NS(id=self.ctx.id,author=c.user,guild=c.guild,channel=c.channel,content=content))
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

    async def test_level_up(self):
        await self.submit('設定角色','卡修斯','1 2 1 -1 0')
        await self.submit('管理動作','施展魔法','魔法','生效','代價','失誤')
        cfg=await pbta.rulebook(self.ctx)
        async def read():
            return await pbta.get_card(self.ctx,cfg,12)
        old=await read()
        await pbta.change_points(self.ctx,cfg,12,old,grant=2)
        with self.assertRaises(ValueError):
            await pbta.change_points(self.ctx,cfg,12,old,grant=2)
        card=await read()
        await pbta.change_points(self.ctx,cfg,12,card,stat='魔法')
        with self.assertRaises(ValueError):
            await pbta.change_points(self.ctx,cfg,12,card,stat='魔法')
        await self.submit('設定角色','改名','1 2 1 -1 0')
        card=await read()
        self.assertEqual(card['points'],1)
        self.assertEqual(card['values'][-1],0)
        self.assertEqual(pbta.totals(card)[-1],1)
        self.assertEqual(len(card['advances']),2)
        for cmd in ('.p 魔法','.p 施展魔法'):
            with patch.object(bot.random,'randint',side_effect=[4,5]):
                result=(await self.message(cmd)).kwargs['embed']
                self.assertIn('**10**',result.description)
                if cmd.endswith('施展魔法'):
                    self.assertIn('生效',result.description)
        await pbta.change_points(self.ctx,cfg,12,card,stat='魔法',refund=True)
        self.assertEqual((await read())['points'],2)
        await pbta.change_points(self.ctx,cfg,12,await read(),grant=-2)
        self.assertEqual((await read())['points'],0)
        with self.assertRaises(ValueError):
            await pbta.change_points(self.ctx,cfg,12,await read(),stat='魔法')

    async def test_level_cap_and_access(self):
        self.ctx.user.id=44
        await self.submit('設定角色','甲','1 2 1 -1 0')
        card=await pbta.get_card(self.ctx,self.cfg,44)
        with self.assertRaises(ValueError):
            await pbta.change_points(self.ctx,self.cfg,44,card,grant=1)
        self.ctx.user.id=12
        await pbta.change_points(self.ctx,self.cfg,44,card,grant=1)
        await self.submit('設定規則','霍格華茲','忠誠 狡詐 聰穎 英勇 魔法','0 1 1 -1 2','2')
        cfg=await pbta.rulebook(self.ctx)
        card=await pbta.get_card(self.ctx,cfg,44)
        with self.assertRaises(ValueError):
            await pbta.change_points(self.ctx,cfg,44,card,stat='魔法')
        self.ctx.user.id=44
        with self.assertRaises(ValueError):
            await pbta.change_points(self.ctx,cfg,44,card,stat='狡詐')
        self.assertEqual((await pbta.get_card(self.ctx,cfg,44))['points'],1)
        await pbta.change_points(self.ctx,cfg,44,card,stat='魔法')
        with self.assertRaises(ValueError):
            await pbta.change_points(self.ctx,cfg,44,await pbta.get_card(self.ctx,cfg,44),stat='魔法',refund=True)

    async def test_legacy_and_template(self):
        await self.submit('設定規則','固定','甲 乙','範本：-1 2')
        cfg=await pbta.rulebook(self.ctx)
        key=pbta.profile_id(self.ctx,cfg,12)
        pbta.database(self.ctx).pbta_characters.insert_one(dict(_id=key,name='舊卡',values=[-1,2],template='範本'))
        card=await pbta.get_card(self.ctx,cfg,12)
        await pbta.change_points(self.ctx,cfg,12,card,grant=1)
        card=await pbta.get_card(self.ctx,cfg,12)
        view=pbta.Panel(cfg,card,True)
        self.assertEqual(len(view.to_components()[0]['components']),5)
        selector=pbta.ChooseStat(cfg,12,card,False)
        selector._values=['甲']
        self.ctx.response.edit_message=AsyncMock()
        await selector.callback(self.ctx)
        confirm=self.ctx.response.edit_message.await_args.kwargs['view']
        await confirm.confirm.callback(self.ctx)
        card=await pbta.get_card(self.ctx,cfg,12)
        self.assertEqual(pbta.totals(card),[0,2])
        self.assertEqual(card['points'],0)
        self.assertIn('甲 +1',pbta.overview(cfg,card).fields[1].value)

    async def set_progress(self, value, rewards='新咒語\n獲得夥伴'):
        form=pbta.ProgressRules(await pbta.rulebook(self.ctx))
        form.children[0]._value=value
        form.children[1]._value=rewards
        await form.on_submit(self.ctx)
        return await pbta.rulebook(self.ctx)

    async def test_failure_progress(self):
        await self.submit('設定角色','甲','1 2 1 -1 0')
        await self.submit('管理動作','施法','魔法','a','b','c')
        with patch.object(bot.random,'randint',side_effect=[3,3]):
            await self.message('.p 施法')
        self.assertNotIn('xp',await pbta.get_card(self.ctx,self.cfg,12))
        cfg=await self.set_progress('2')
        with patch.object(bot.random,'randint',side_effect=[3,4,1,1,3,3,2,2]):
            await self.message('.p 施法')
            await self.message('.p 2d6')
            first=(await self.message('.p 魔法')).kwargs['embed']
            self.assertIn('1/2',first.fields[0].value)
            second=(await self.message('.p 施法')).kwargs['embed']
            self.assertIn('可升級 1 次',second.fields[0].value)
        card=await pbta.get_card(self.ctx,cfg,12)
        self.assertEqual((card['xp'],card['points']),(0,1))
        await pbta.record_failure(self.ctx,cfg,12,card)
        self.assertEqual((await pbta.get_card(self.ctx,cfg,12))['xp'],0)
        await self.set_progress('')
        with patch.object(bot.random,'randint',return_value=1):
            await self.message('.p 魔法')
        self.assertEqual((await pbta.get_card(self.ctx,cfg,12))['xp'],0)

    async def test_rewards_and_concurrency(self):
        import asyncio
        await self.submit('設定角色','甲','1 2 1 -1 0')
        cfg=await self.set_progress('1')
        old=await pbta.get_card(self.ctx,cfg,12)
        await asyncio.gather(*(pbta.record_failure(NS(id=i,client=self.ctx.client,guild=self.ctx.guild,channel=self.ctx.channel),
                                                  cfg,12,old) for i in [11,12,11]))
        card=await pbta.get_card(self.ctx,cfg,12)
        self.assertEqual(card['points'],2)
        self.ctx.response.edit_message=AsyncMock()
        upgrade=pbta.Upgrade(cfg,12,card)
        select=next(c for c in upgrade.children if isinstance(c,pbta.RewardSelect))
        select._values=['0']
        await select.callback(self.ctx)
        confirm=self.ctx.response.edit_message.await_args.kwargs['view']
        await confirm.confirm.callback(self.ctx)
        with self.assertRaises(ValueError):
            await pbta.change_points(self.ctx,cfg,12,card,reward='不能重複')
        card=await pbta.get_card(self.ctx,cfg,12)
        modal=pbta.CustomReward(cfg,card)
        modal.text._value='成為球隊隊長'
        await modal.on_submit(self.ctx)
        await self.ctx.response.edit_message.await_args.kwargs['view'].confirm.callback(self.ctx)
        card=await pbta.get_card(self.ctx,cfg,12)
        self.assertEqual(card['rewards'],['新咒語','成為球隊隊長'])
        self.assertEqual(card['points'],0)
        self.assertEqual(pbta.totals(card),[1,2,1,-1,0])
        self.assertIn('成為球隊隊長',pbta.RewardHistory(card['rewards']).render().description)
        with self.assertRaises(ValueError):
            await pbta.change_points(self.ctx,cfg,12,card,reward='額外獎勵')

    async def test_threshold_permission_and_switch(self):
        self.ctx.user.id=99
        cfg=await self.set_progress('3')
        self.assertFalse(cfg.get('threshold'))
        self.ctx.user.id=12
        self.assertFalse((await self.set_progress('0')).get('threshold'))
        await self.set_progress('3')
        await self.submit('設定規則','別團','力量 智力','')
        self.assertFalse((await pbta.rulebook(self.ctx)).get('threshold'))
        await self.submit('設定規則','霍格華茲','忠誠 狡詐 聰穎 英勇 魔法','0 1 1 -1 2')
        self.assertEqual((await pbta.rulebook(self.ctx))['threshold'],3)

    async def test_numeric_character_prompt(self):
        config = pbta.rules('團', '英勇 狡詐 聰穎 忠誠 魔法', '0 1 1 -1 2')
        def prompt(card=None):
            return pbta.Form('設定角色', config, card).children[1].to_component_dict()
        field = prompt()
        self.assertIn('英勇、狡詐、聰穎、忠誠、魔法', field['label'])
        self.assertEqual(field['placeholder'], '0 1 1 -1 2')
        self.assertEqual(prompt(dict(name='甲',values=[2,1,1,0,-1]))['value'],'2 1 1 0 -1')
        config = pbta.rules('團',' '.join(f'屬性{i}' for i in range(20)), '')
        self.assertLessEqual(len(prompt()['label']),45)
        self.assertEqual(len(pbta.numbers(prompt()['placeholder'],20)),20)
        config = pbta.rules('團','智 力','範例：1 2')
        self.assertEqual(prompt()['label'],'模板名稱')
