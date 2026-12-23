import unittest
from copy import deepcopy
from tempfile import TemporaryDirectory

import mongomock
from player_storage import PlayerStore, FILES, read_files, unpack


class Migration(unittest.TestCase):
    def setUp(self):
        self.db = mongomock.MongoClient().dicebot_db
        self.store = PlayerStore(self.db)
        self.source = dict(zip(FILES, [{'1':{'2':{'卡.一':{'san_cur':45}}}},
                                       {'1:3:2':'卡.一'}, {'1:3:2':{'skills':{}}}]))
        self.store.initialize(self.source)

    def test_restore(self):
        changed = deepcopy(self.source)
        changed[FILES[0]]['1']['2']['卡.一']['san_cur'] = 40
        changed[FILES[1]].clear()
        self.store.write(changed)
        self.assertEqual(PlayerStore(self.db).load(), changed)
        self.store.restore('original')
        self.assertEqual(self.store.load(), self.source)
        self.assertEqual(unpack(self.store.history.find_one({'_id':{'$regex':'^restore-'}})), changed)

    def test_missing(self):
        with TemporaryDirectory() as path, self.assertRaises(FileNotFoundError):
            read_files(path)
        with self.assertRaises(RuntimeError):
            PlayerStore(mongomock.MongoClient().empty).load()

    def test_stale(self):
        second = PlayerStore(self.db)
        second.load()
        self.store.write({**self.source, FILES[2]:{}})
        with self.assertRaises(RuntimeError):
            second.write(self.source)

    def test_tampered(self):
        self.store.history.update_one({'_id':'original'}, {'$set':{'digest':'bad'}})
        with self.assertRaises(ValueError):
            self.store.restore('original')
        self.assertEqual(self.store.load(), self.source)

    def test_rotation(self):
        for i in range(36):
            self.store.write({**self.source, FILES[2]:{'1:3:2':{'n':i}}})
        self.assertEqual(self.store.history.count_documents({}), 31)
        self.store.restore('original')
        self.assertEqual(self.store.load(), self.source)

    def test_verified_start(self):
        import tarfile, json
        from pathlib import Path
        from unittest.mock import patch
        from player_storage import start_players
        remote = PlayerStore(mongomock.MongoClient().empty)
        with TemporaryDirectory() as tmp, patch('player_storage.connect', return_value=remote):
            root = Path(tmp)
            base = root / 'dice'
            base.mkdir()
            for name, data in self.source.items():
                (base/name).write_text(json.dumps(data))
            (root/'player-import.txt').write_text('backup.tar.gz')
            with tarfile.open(root/'backup.tar.gz','w:gz') as tar:
                tar.add(base,arcname='./dice')
            conflict = root/FILES[0]
            conflict.write_text('{}')
            with self.assertRaises(SystemExit):
                start_players('test',base,root)
            self.assertEqual(remote.live.count_documents({}),0)
            conflict.unlink()
            self.assertEqual(start_players('test',base,root).load(),self.source)
            (base/FILES[0]).unlink()
            self.assertEqual(start_players('test',base,root).load(),self.source)

    def test_bot_integration(self):
        import dice_bot as bot
        from unittest.mock import patch
        with patch.object(bot, 'player_store', self.store), patch.object(bot, 'FILES', FILES, create=True):
            pc = bot.PCCardManager()
            active = bot.PCActiveManager()
            growth = bot.GrowthManager()
            self.assertEqual(active.get_active(1,3,2),'卡.一')
            self.assertTrue(growth.is_active(1,3,2))
            pc.save_card(1,2,'新卡',{'san_cur':60})
            active.set_active(1,3,2,'新卡')
            self.store.load()
            self.assertEqual(bot.PCCardManager().get_card(1,2,'新卡')['san_cur'],60)
            self.assertEqual(bot.PCActiveManager().get_active(1,3,2),'新卡')
