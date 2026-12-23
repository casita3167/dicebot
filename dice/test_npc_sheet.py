import unittest
from unittest.mock import AsyncMock, patch
import mongomock
from test_play_menu import interaction,bot
import npc_sheet as ns

DATA = 'NPC 名稱,忠誠,狡詐,聰穎,英勇,魔法\n甲,3,-1,0,1,2\n乙,0,1,1,3,5'

class TestSheet(unittest.IsolatedAsyncioTestCase):
    def setUp(self):
        self.c = interaction(12)
        self.c.client = type('Bot', (), {'party_client':mongomock.MongoClient(),
            'pbta_is_gm':staticmethod(lambda g,c,u:u==12),'pbta_roller':staticmethod(bot.pbta_check)})()
        self.c.response.edit_message=AsyncMock()

    def test_parse(self):
        self.assertEqual(ns.parse(DATA.encode())[1]['values'][-1],5)
        for raw in (DATA+'\n甲,0,0,0,0,0',DATA[:-1],DATA+'x','<html>',DATA.splitlines()[0]):
            with self.assertRaises(ValueError):
                ns.parse(raw.encode())
        with self.assertRaises(ValueError):
            ns.sheet_id('https://other.example/d/1234567890123456')

    async def test_sync(self):
        ctx=self.c
        self.assertIn('同步試算表',[x.label for x in bot.NpcFormView(1).children])
        with patch.object(ns,'download',AsyncMock(return_value=ns.parse(DATA.encode()))) as fetch:
            await ns.sync(ctx,'abc',None)
            doc=await ns.current(ctx)
            picker=ns.Picker(doc,0,0)
            await picker.children[2].callback(ctx)
            self.assertIn('甲｜狡詐',ctx.response.send_message.await_args.args[0])
            self.assertIn('-1',ctx.response.send_message.await_args.args[0])
            await ns.sync(ctx,'abc',1)
            with self.assertRaises(ValueError):
                await ns.sync(ctx,'abc',1)
            fetch.side_effect=ValueError()
            with self.assertRaises(ValueError):
                await ns.sync(ctx,'abc',2)
            self.assertEqual((await ns.current(ctx))['version'],2)
            ctx.channel.id=3
            self.assertIsNone(await ns.current(ctx))
            ctx.user.id=13
            with self.assertRaises(ValueError):
                await ns.current(ctx)
