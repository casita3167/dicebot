import unittest
from datetime import datetime, date, timezone, timedelta
from types import SimpleNamespace as NS
from unittest.mock import AsyncMock
import mongomock
import daily_tarot as tarot
import party_poll as party


class Tests(unittest.IsolatedAsyncioTestCase):
    def setUp(self):
        self.poll = dict(_id=7, guild=1, channel=2, votes={}, dates=['2027-01-01'], rev=0,
                         closed=False, owner=3, needed=1, title='試團', note='')

    def test_dates(self):
        day = date(2026,12,23)
        self.assertEqual(party.parse_dates('1/1、12/25 12/25', day), ['2026-12-25','2027-01-01'])
        for invalid in ('2025-01-02', '2/30', '1/1 1/2 1/3 1/4 1/5 1/6 1/7 1/8'):
            with self.assertRaises(ValueError):
                party.parse_dates(invalid, day)

    def test_gm_and_players(self):
        p = self.poll
        party.apply_vote(p, 'alice', [[],[],[1]], None)
        party.apply_vote(p, 'bob', [[],[1],[]], None)
        self.assertNotIn('✅', party.poll_embed(p).description)
        for bad in ([[1],[1],[]], [[],[],[1]]):
            with self.assertRaises(ValueError):
                party.apply_vote(p, 'carol', bad, None)
        party.apply_vote(p,'bob',[[1],[],[]],p['votes']['bob'])
        embed = party.poll_embed(p)
        self.assertIn('✅', embed.description)
        self.assertNotIn('alice', str(embed.to_dict()))
        with self.assertRaises(ValueError):
            party.apply_vote(p,'bob',[[],[],[]],None)
        party.apply_vote(p, 'alice', [[],[],[]],p['votes']['alice'])
        self.assertNotIn('✅', party.poll_embed(p).description)

    async def test_board(self):
        client = NS(party_client=mongomock.MongoClient())
        msg = NS(id=7, edit=AsyncMock(), jump_url='https://discord.com/test')
        ctx = NS(guild=NS(id=1),channel=NS(id=2,send=AsyncMock(return_value=msg)),client=client,
                 permissions=NS(send_messages=True),user=NS(id=3),response=NS(defer=AsyncMock()),
                 message=msg,edit_original_response=AsyncMock())
        form = party.CreatePoll()
        for item, value in zip(form.children, ['試團','1/1 1/2 1/3 1/4 1/5 1/6 1/7','2','']):
            item._value = value
        await form.on_submit(ctx)
        board = party.Board()
        self.assertTrue(board.is_persistent())
        await board.vote.callback(ctx)
        ballot = ctx.edit_original_response.await_args.kwargs['view']
        self.assertEqual(len(ballot.to_components()[0]['components'][0]['options']),21)
        ballot.answers = [[1], [2], [3]]
        await ballot.save.callback(ctx)
        self.assertEqual((await party.load(ctx,7))['votes']['3'],ballot.answers)
        ctx.user.id=4
        with self.assertRaises(ValueError):
            await board.toggle.callback(ctx)
        ctx.user.id=3
        await board.toggle.callback(ctx)
        self.assertTrue((await party.load(ctx,7))['closed'])
        with self.assertRaises(ValueError):
            await board.vote.callback(ctx)
        await board.toggle.callback(ctx)
        self.assertFalse((await party.load(ctx,7))['closed'])

    def test_tarot(self):
        first=datetime(2026,12,23,15,59,tzinfo=timezone.utc)
        self.assertEqual(len(tarot.CARDS),22)
        for uid in range(50):
            a=tarot.draw(uid,first)
            self.assertEqual(a.to_dict(),tarot.draw(uid,first-timedelta(hours=20)).to_dict())
            self.assertIn('2026-12-24',tarot.draw(uid,first+timedelta(minutes=1)).footer.text)
            self.assertIn(a.title[-2:],('正位','逆位'))
