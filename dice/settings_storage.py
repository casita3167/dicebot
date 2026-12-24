"""Campaign settings in dicebot_db, independent of player snapshots."""
import json
from pathlib import Path
from zlib import compress, decompress

from pymongo.errors import DuplicateKeyError

FILES = (
    'gm_data.json', 'channel_active_gm.json', 'crit_range_data.json',
    'growth_channel_whitelist.json', 'cmd_data.json', 'npc_card_data.json',
    'init_sessions_data.json', 'init_panel_data.json', 'chase_panel_data.json',
    'melee_pending_data.json', 'chase_sessions_data.json',
)
KEYS = {name: Path(name).stem for name in FILES}


def encode(value):
    if not isinstance(value, dict):
        raise ValueError('設定必須是 JSON 物件')
    return compress(json.dumps(value, ensure_ascii=False, allow_nan=False).encode())


def decode(blob):
    raw = json.loads(decompress(blob))
    if not isinstance(raw, dict):
        raise ValueError('設定格式錯誤')
    return raw


def initial_data(root, backup=None):
    root = Path(root).resolve()
    result = {}
    for name in FILES:
        path = root / name
        if not path.exists() and backup:
            path = Path(backup) / name
        result[name] = json.loads(path.read_text(encoding='utf-8-sig')) if path.exists() else {}
    return result


class Settings:
    """Atomic bootstrap. One revision per category, retaining original and previous."""
    def __init__(self, db, root, backup=None):
        self.collection = db['campaign_settings']
        doc = self.collection.find_one({'_id': 'current'})
        if doc is None:
            data = initial_data(root, backup)
            fields = {}
            for name, value in data.items():
                blob = encode(value)
                fields[KEYS[name]] = dict(rev=0, original=blob, current=blob)
            try:
                self.collection.insert_one({'_id': 'current', **fields})
            except DuplicateKeyError:
                # Another instance won initialization. Its committed data takes priority.
                pass
            doc = self.collection.find_one({'_id': 'current'})
        self.fields = {}
        for key in KEYS.values():
            field = doc[key]
            decode(field['original'])
            decode(field['current'])
            self.fields[key] = field
        print('MongoDB campaign settings loaded: ' + str({
            name: len(self.read(name)) for name in FILES
        }), flush=True)

    def read(self, name):
        return decode(self.fields[KEYS[name]]['current'])

    def reload(self, name):
        key = KEYS[name]
        self.fields[key] = self.collection.find_one({'_id': 'current'}, {key: 1})[key]
        return self.read(name)

    def write(self, name, value):
        key = KEYS[name]
        field = self.fields[key]
        blob = encode(value)
        result = self.collection.update_one(
            {'_id': 'current', key + '.rev': field['rev']},
            {'$set': {key + '.previous': field['current'], key + '.current': blob},
             '$inc': {key + '.rev': 1}})
        if result.matched_count != 1:
            raise RuntimeError('設定已由其他執行個體更新')
        field.update(current=blob, rev=field['rev'] + 1)
