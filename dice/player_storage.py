"""Run with the bot stopped: python player_storage.py import|list|verify|restore [backup_id]."""
import argparse
import hashlib
import json
import os
import zlib
from datetime import datetime, timezone
from pathlib import Path
from uuid import uuid4

from dotenv import load_dotenv
from pymongo import MongoClient
from pymongo.write_concern import WriteConcern

FILES = ('pc_card_data.json', 'pc_active_data.json', 'growth_data.json')


def check(data):
    if set(data) != set(FILES) or not all(isinstance(v, dict) for v in data.values()):
        raise ValueError('三份玩家資料必須完整且為 JSON 物件')
    cards, active, growth = (data[k] for k in FILES)
    count = 0
    for guild in cards.values():
        for user in guild.values():
            for card in user.values():
                if not isinstance(card, dict):
                    raise ValueError('角色卡格式錯誤')
                count += 1
    missing = 0
    for key, alias in active.items():
        gid, _, uid = key.split(':')
        if not isinstance(alias, str):
            raise ValueError('啟用紀錄格式錯誤')
        missing += alias not in cards.get(gid, {}).get(uid, {})
    if not all(isinstance(v, dict) for v in growth.values()):
        raise ValueError('成長紀錄格式錯誤')
    return dict(cards=count, active=len(active), growth=len(growth), unresolved=missing)


def read_files(directory):
    data = {f: json.loads((Path(directory) / f).read_text(encoding='utf-8-sig')) for f in FILES}
    check(data)
    return data


def pack(data):
    counts = check(data)
    raw = json.dumps(data, sort_keys=True, ensure_ascii=False, allow_nan=False).encode()
    payload = zlib.compress(raw, 3)
    if len(payload) > 15 * 1024 * 1024:
        raise ValueError('資料超過單筆儲存上限，已停止寫入')
    return dict(payload=payload, digest=hashlib.sha256(raw).hexdigest(), counts=counts,
                version=uuid4().hex, created=datetime.now(timezone.utc))


def unpack(doc):
    if not doc:
        raise RuntimeError('找不到玩家資料，禁止以空資料啟動')
    raw = zlib.decompress(doc['payload'])
    if hashlib.sha256(raw).hexdigest() != doc['digest']:
        raise ValueError('資料驗證失敗')
    data = json.loads(raw)
    if check(data) != doc['counts']:
        raise ValueError('筆數驗證失敗')
    return data


class PlayerStore:
    def __init__(self, db):
        self.live = db.player_state
        self.history = db.player_snapshots

    def load(self):
        doc = self.live.find_one({'_id': 'current'})
        self.data = unpack(doc)
        self.version = doc['version']
        return self.data

    def snapshot(self, doc, key):
        unpack(doc)
        record = dict(doc, _id=key)
        self.history.update_one({'_id': key}, {'$setOnInsert': record}, upsert=True)
        saved = self.history.find_one({'_id': key})
        unpack(saved)
        if saved['digest'] != doc['digest']:
            raise RuntimeError('備份與來源不同，拒絕覆蓋')

    def initialize(self, data):
        if not check(data)['cards']:
            raise ValueError('禁止以空角色庫初始化')
        doc = pack(data)
        self.snapshot(doc, 'original')
        self.live.insert_one(dict(doc, _id='current'))
        return check(self.load())

    def write(self, data, restoring=False):
        old = self.live.find_one({'_id': 'current', 'version': self.version})
        if not old:
            raise RuntimeError('資料版本已變動，已阻止覆寫')
        new = pack(data)
        if new['digest'] == old['digest']:
            return
        prefix = 'restore-' if restoring else 'auto-'
        self.snapshot(old, prefix + old['version'])
        result = self.live.replace_one({'_id': 'current', 'version': self.version}, new)
        if not result.matched_count:
            raise RuntimeError('其他程序已更新玩家資料')
        self.version = new['version']
        self.data = data
        # Only expire rolling copies. Original and pre-restore backups are permanent.
        try:
            rows = self.history.find({'_id': {'$regex': '^auto-'}}, {'_id': 1}).sort('created', -1).skip(30)
            for row in rows:
                self.history.delete_one({'_id': row['_id']})
        except Exception:
            print('自動備份清理失敗，保留舊版本')

    def restore(self, key):
        self.load()
        data = unpack(self.history.find_one({'_id': key}))
        self.write(data, restoring=True)
        if self.load() != data:
            raise RuntimeError('還原核對失敗')
        return check(data)


def connect(uri):
    if not uri:
        raise RuntimeError('缺少 MONGO_URI')
    client = MongoClient(uri, serverSelectionTimeoutMS=5000, socketTimeoutMS=10000)
    return PlayerStore(client.get_database('dicebot_db', write_concern=WriteConcern(w='majority')))


def main():
    load_dotenv()
    parser = argparse.ArgumentParser()
    parser.add_argument('action', choices=['import', 'verify', 'list', 'restore'])
    parser.add_argument('backup_id', nargs='?')
    parser.add_argument('--directory', default='.')
    args = parser.parse_args()
    store = connect(os.getenv('MONGO_URI'))
    if args.action == 'list':
        for row in store.history.find({}, {'payload': 0}).sort('created', -1):
            print(row['_id'], row['created'], row['counts'])
    elif args.action == 'restore':
        if not args.backup_id:
            parser.error('請指定要還原的備份 ID')
        print(store.restore(args.backup_id))
    else:
        source = read_files(args.directory)
        if args.action == 'import':
            store.initialize(source)
        if store.load() != source:
            raise RuntimeError('線上資料與來源不符')
        print('核對一致', check(source))


if __name__ == '__main__':
    main()


def start_players(uri, base, root):
    """One-time opt-in via a local player-import.txt containing a backup filename.
    After activation the marker is no longer needed. Never import over an existing DB.
    """
    import tarfile
    base, root = Path(base).resolve(), Path(root).resolve()
    marker = root / 'player-import.txt'
    status = root / 'player-storage-status.txt'
    def report(message):
        print(message, flush=True)
        temp = status.with_suffix('.tmp')
        temp.write_text(message, encoding='utf-8')
        temp.replace(status)

    try:
        store = connect(uri)
        if store.live.find_one({'_id': 'current'}, {'_id': 1}):
            data = store.load()
            unpack(store.history.find_one({'_id': 'original'}))
        else:
            if not marker.is_file():
                raise RuntimeError('缺少首次匯入的備份檔名')
            archive = marker.read_text(encoding='utf-8-sig').strip()
            if Path(archive).name != archive or not archive.endswith('.tar.gz'):
                raise ValueError('備份檔名錯誤')
            data = read_files(base)
            for name in FILES:
                new_file = root / name
                if new_file.exists() and json.loads(new_file.read_text(encoding='utf-8-sig')) != data[name]:
                    raise RuntimeError('資料夾有衝突，已停止搬移')
            with tarfile.open(root / archive, 'r:gz') as tar:
                members = {Path(m.name).as_posix():m for m in tar if m.isfile()}
                for name in FILES:
                    member = members[(base.relative_to(root) / name).as_posix()]
                    with tar.extractfile(member) as f:
                        if json.load(f) != data[name]:
                            raise RuntimeError('備份與目前資料不同，已停止搬移')
            store.initialize(data)
            if store.load() != data or unpack(store.history.find_one({'_id':'original'})) != data:
                raise RuntimeError('匯入驗證失敗')
        report('MongoDB verified ' + json.dumps(check(data)) + ' ' + datetime.now(timezone.utc).isoformat())
        return store
    except Exception as err:
        report('Migration stopped: ' + type(err).__name__ + ' ' + datetime.now(timezone.utc).isoformat())
        raise SystemExit(1) from None
