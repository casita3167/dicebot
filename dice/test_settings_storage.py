import os
import json
import unittest
from contextlib import chdir
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
import mongomock
import settings_storage as storage

with TemporaryDirectory() as folder, chdir(folder), patch.dict(os.environ, MONGO_URI=''):
    import dice_bot as bot


class CampaignTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.db = mongomock.MongoClient().dicebot_db
        self.backup = self.root / 'dice'
        self.backup.mkdir()
        for name, value in [('SETTINGS_FILES', storage.FILES), ('settings_store', None)]:
            p = patch.object(bot, name, value, create=True)
            p.start()
            self.addCleanup(p.stop)

    def connect(self):
        bot.settings_store = storage.Settings(self.db, self.root, self.backup)
        return bot.settings_store

    def test_all_categories_follow_host(self):
        self.connect()
        gm = bot.GMManager()
        gm.add_gm(1, 2, 3, '主持人')
        bot.ActiveGMManager().set_active(1, 2, 3)
        bot.CritRangeManager().set_range(1, 3, [1], [100])
        bot.CmdManager().add_cmd(1, '$報.時', 'hello')
        bot.InitPanelTracker().set_panel(1, 2, 55)
        bot.ChasePanelTracker().set_panel(1, 2, 66)
        bot.MeleePendingStore().put(77, {'atk': 42})
        npc = bot.NpcCardManager()
        npc.data[1] = {'$名字.一': {'hp': 7}}
        npc.save()
        whitelist = bot.GrowthChannelWhitelist()
        whitelist.data[1] = {3: [2]}
        whitelist.save()
        for name in ('chase_sessions_data.json', 'init_sessions_data.json'):
            state = bot.SessionStore(name)
            state.data[1, 2] = {'entries': {}, 'obstacles': {2: '門'}, 'hazards': {}}
            state.save()
        self.assertEqual(list(self.root.glob('*.json')), [])
        self.connect()
        self.assertEqual(bot.GMManager().get_gm_users(1, 2), [3])
        self.assertEqual(bot.GMManager().get_gms(1, 999), [])
        self.assertEqual(bot.ActiveGMManager().get_active(1, 2), 3)
        self.assertEqual(bot.CritRangeManager().data[1][3]['crit'], [1])
        self.assertEqual(bot.CmdManager().data[1]['$報.時'], 'hello')
        self.assertEqual(bot.InitPanelTracker().get_panel(1, 2), 55)
        self.assertEqual(bot.ChasePanelTracker().get_panel(1, 2), 66)
        self.assertEqual(bot.MeleePendingStore().get(77), {'atk': 42})
        self.assertEqual(bot.NpcCardManager().data[1]['$名字.一']['hp'], 7)
        self.assertEqual(bot.GrowthChannelWhitelist().data[1][3], [2])
        self.assertEqual(bot.SessionStore('chase_sessions_data.json').data[1, 2]['obstacles'][2], '門')
        self.assertEqual(bot.SessionStore('init_sessions_data.json').data[1, 2]['entries'], {})
        self.assertEqual(self.db.list_collection_names(), ['campaign_settings'])

    def test_live_wins_and_clear_survives(self):
        name = 'gm_data.json'
        (self.backup / name).write_text('{"1:2":[{"user_id":4}]}')
        (self.root / name).write_text('{"1:2":[{"user_id":3}]}')
        self.connect()
        gm = bot.GMManager()
        self.assertEqual(gm.get_gm_users(1, 2), [3])
        gm.clear_gms(1, 2)
        self.connect()
        self.assertEqual(bot.GMManager().get_gms(1, 2), [])
        doc = self.db.campaign_settings.find_one()['gm_data']
        self.assertEqual(storage.decode(doc['original'])['1:2'][0]['user_id'], 3)

    def test_corrupt_source(self):
        (self.root / 'cmd_data.json').write_text('{')
        with self.assertRaises(ValueError):
            self.connect()
        self.assertIsNone(self.db.campaign_settings.find_one())

    def test_stale_writers_reload(self):
        self.connect()
        old = bot.GMManager()
        self.connect()
        bot.GMManager().add_gm(1, 2, 3)
        with self.assertRaises(RuntimeError):
            old.add_gm(1, 2, 4)
        self.assertEqual(old.get_gm_users(1, 2), [3])

    def test_failed_save_restores_shared_session_dict(self):
        store = self.connect()
        sessions = bot.SessionStore('init_sessions_data.json')
        alias = sessions.data
        alias[1, 2] = {'entries': {}}
        with patch.object(store, 'write', side_effect=TimeoutError), self.assertRaises(RuntimeError):
            sessions.save()
        self.assertIs(sessions.data, alias)
        self.assertEqual(alias, {})

    def test_backup_only_first_boot(self):
        path = self.backup / 'gm_data.json'
        path.write_text('{"1":[{"user_id":9}],"1:2":[{"user_id":3}]}')
        self.connect()
        self.assertEqual(bot.GMManager().get_gm_users(1, 2), [3])
        self.assertFalse(bot.GMManager().is_gm_anywhere_in_guild(1, 9))
        path.write_text('{}')
        self.connect()
        self.assertEqual(bot.GMManager().get_gm_users(1, 2), [3])
