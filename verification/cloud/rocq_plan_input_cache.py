"""Lossless zstd storage for disposable recovery/plan-inputs pairs only.

Plan on an idle cache, review the report and commit it under its digest.
Verification is read-only. Retire and restore are dry runs without --apply.
Restore before passing these paths to a planner. Keep all build files intact.
"""
import argparse
from contextlib import ExitStack
import fcntl
import os
from pathlib import Path
import re
import stat
import sys

import zstandard as zstd

from linux_job import DEFAULT_LOCK
from rocq_diagnostic_archive import READ, digest, directory, encode, need, parse, snapshot
from rocq_incremental import validate_plan
from rocq_refused_copies import BASE, EVIDENCE, FLAGS, committed, read_member, restore_one
from rocq_startup_copies import metadata, SHA256

ROOT = BASE/'recovery'/'plan-inputs'
INDEXES = EVIDENCE/'rocq-plan-inputs-v1'
PAIR = ('plan.json','pins.json')
PACKED = {leaf+'.zst' for leaf in PAIR}
ALLOWED = set(PAIR) | PACKED
NAME = re.compile(r'(?:agua|main|x64)(?:-[a-z0-9]+)+-v[1-9][0-9]*')
LIMIT = 8 << 20
LEVEL = 9


def ordered_name(name):
    need(isinstance(name,str) and NAME.fullmatch(name) and len(name) <= 180, 'unrecognized cache name')
    return name


def decode(raw, row):
    need(len(raw) == row['packed_bytes'] and digest(raw) == row['packed_sha256'], 'compressed digest differs')
    frame = zstd.get_frame_parameters(raw)
    need(frame.content_size == row['bytes'] and 0 < frame.content_size <= LIMIT
         and frame.window_size <= LIMIT and frame.has_checksum and frame.dict_id == 0, 'invalid zstd frame')
    data = zstd.ZstdDecompressor().decompress(raw,max_output_size=LIMIT,allow_extra_data=False)
    need(len(data) == row['bytes'] and digest(data) == row['sha256'], 'decoded bytes differ')
    return data


def pack(data):
    return zstd.ZstdCompressor(level=LEVEL,write_checksum=True,write_content_size=True).compress(data)


def validate(values):
    plan,pins = [parse(values[leaf]) for leaf in PAIR]
    need(plan['schema'] == 1 and all(plan[k] is False for k in FLAGS), 'not a provisional plan')
    validate_plan(plan,pins)


def opened(stack, name, nested=None):
    path = ROOT/ordered_name(name)
    fd = stack.enter_context(directory(path))
    if nested is None:
        nested = set(os.listdir(fd)) == {'inputs'}
    if nested:
        need(set(os.listdir(fd)) == {'inputs'}, 'unexpected nested layout')
        path = path/'inputs'
        fd = stack.enter_context(directory(path))
    st = os.fstat(fd)
    need(st.st_uid == os.geteuid() and st.st_gid == os.getegid() and stat.S_IMODE(st.st_mode) == 0o700
         and not os.listxattr(fd), 'unsafe cache directory')
    need(set(os.listdir(fd)) <= ALLOWED, 'foreign files in cache')
    return path,fd,nested


def bound(path,fd):
    with directory(path) as now:
        need(os.path.samestat(os.fstat(now),os.fstat(fd)), 'cache path replaced')


def read(fd,leaf):
    st = os.stat(leaf,dir_fd=fd,follow_symlinks=False)
    need(metadata(st)[0] == 0o600 and 0 < st.st_size <= LIMIT, 'unsupported cache file')
    data,attrs,sig = read_member(fd,leaf)
    need(sig == snapshot(st), 'cache file changed')
    return data,attrs,sig


def proposal(name):
    with ExitStack() as stack:
        path,fd,nested = opened(stack,name)
        before = snapshot(os.fstat(fd))
        listing = set(os.listdir(fd))
        if PACKED <= listing:
            # Prior batches, including rehydrated pairs, retain their own index.
            return None
        need(listing == set(PAIR), 'partial pair or interrupted operation: '+name)
        values,files = {},{}
        for leaf in PAIR:
            data,(mode,stamp,size),_ = read(fd,leaf)
            compressed = pack(data)
            row = dict(mode=mode,mtime_ns=stamp,bytes=size,sha256=digest(data),
                       packed_bytes=len(compressed),packed_sha256=digest(compressed))
            need(len(compressed) < size and decode(compressed,row) == data, 'round trip failed')
            values[leaf],files[leaf] = data,row
        validate(values)
        bound(path,fd)
        need(before == snapshot(os.fstat(fd)), 'cache changed during planning')
        return dict(nested=nested,mtime_ns=os.fstat(fd).st_mtime_ns,files=files)


def index(pairs):
    flat = [file for row in pairs.values() for file in row['files'].values()]
    total = sum(f['bytes'] for f in flat)
    packed = sum(f['packed_bytes'] for f in flat)
    return dict(schema=1,files=len(flat),raw_bytes=total,packed_bytes=packed,
                logical_savings=total-packed,level=LEVEL,pairs=pairs,**FLAGS)


def checked(fd,leaf,row,packed):
    key = leaf+'.zst' if packed else leaf
    raw,(mode,stamp,size),sig = read(fd,key)
    need(mode == row['mode'] and stamp == row['mtime_ns'], 'file metadata changed')
    if packed:
        raw = decode(raw,row)
    need(len(raw) == row['bytes'] and digest(raw) == row['sha256'], 'file hash changed')
    return raw,sig


def inspect(path,fd,entry,action,*,post=False):
    listing = set(os.listdir(fd))
    need(listing <= ALLOWED and set(entry['files']) == set(PAIR), 'unexpected cache roster')
    need((action == 'restore' and not post) or os.fstat(fd).st_mtime_ns == entry['mtime_ns'],
         'directory mtime differs, check for interrupted storage')
    values,work = {},[]
    for leaf in PAIR:
        row = entry['files'][leaf]
        plain = leaf in listing
        packed = leaf+'.zst' in listing
        need(plain or packed,'both copies missing')
        if plain:
            values[leaf] = checked(fd,leaf,row,False)[0]
        if packed:
            unpacked = checked(fd,leaf,row,True)[0]
            need(not plain or values[leaf] == unpacked,'compressed copy differs')
            values[leaf] = unpacked
        if action == 'retire' and plain:
            # Independently reproduce the reviewed zstd frame before writing.
            if not packed:
                need(decode(pack(values[leaf]),row) == values[leaf], 'different compressor')
            work.append(leaf)
        elif action == 'restore' and not plain:
            work.append(leaf)
        elif action == 'verify':
            need(packed,'missing compressed backup')
    validate(values)
    bound(path,fd)
    return work


def update(path,fd,stage,entry,work,action):
    try:
        for leaf in work:
            row = entry['files'][leaf]
            compressed = leaf+'.zst'
            retiring = action == 'retire'
            data,sig = checked(fd,leaf,row,not retiring)
            bound(path,fd)
            if retiring:
                if compressed not in os.listdir(fd):
                    raw = pack(data)
                    need(decode(raw,row) == data, 'changed compressor')
                    restore_one(stage,fd,compressed,[row['mode'],row['mtime_ns'],len(raw)],raw)
                os.fsync(fd)
                recovered,backup = checked(fd,leaf,row,True)
                need(recovered == data and checked(fd,leaf,row,False) == (data,sig),
                     'backup or raw file changed')
                bound(path,fd)
                for key,expected in ((compressed,backup),(leaf,sig)):
                    need(snapshot(os.stat(key,dir_fd=fd,follow_symlinks=False)) == expected,
                         'changed before retirement')
                os.unlink(leaf,dir_fd=fd)
            else:
                restore_one(stage,fd,leaf,[row['mode'],row['mtime_ns'],len(data)],data)
                need(checked(fd,leaf,row,False)[0] == data,'restore readback differs')
            os.fsync(fd)
    finally:
        os.utime(fd,ns=(entry['mtime_ns'],entry['mtime_ns']))
        os.fsync(fd)
        os.fsync(stage)


def execute(action,checksum=None,only=None,apply=False,exclude=()):
    need(action in ('plan','verify','retire','restore') and (not apply or action in ('retire','restore'))
         and ((action == 'plan' and checksum is None) or
              (action != 'plan' and not exclude and isinstance(checksum,str) and SHA256.fullmatch(checksum))),
         'invalid operation')
    if only is not None:
        ordered_name(only)
    with ExitStack() as stack:
        parent = stack.enter_context(directory(DEFAULT_LOCK.parent))
        lock = stack.enter_context(os.fdopen(os.open(DEFAULT_LOCK.name,READ,dir_fd=parent),'rb'))
        metadata(os.fstat(lock.fileno()))
        fcntl.flock(lock,fcntl.LOCK_EX | fcntl.LOCK_NB)
        native = stack.enter_context(directory(BASE))
        fcntl.flock(native,fcntl.LOCK_EX | fcntl.LOCK_NB)
        root = stack.enter_context(directory(ROOT))
        if action == 'plan':
            names = set(os.listdir(root))
            need(set(exclude) <= names and (not only or only in names and not exclude),'invalid selection')
            pairs = {}
            for name in sorted(({only} if only else names)-set(exclude)):
                row = proposal(name)
                if row is not None:
                    pairs[name] = row
            bound(ROOT,root)
            need(pairs, 'no fresh uncompressed pairs')
            return index(pairs)
        report = parse(committed(INDEXES/(checksum+'.json'),checksum))
        pairs = report['pairs']
        need(pairs and all(ordered_name(n) for n in pairs)
             and digest(encode(index(pairs))+b'\n') == checksum and (only is None or only in pairs),
             'different index or selection')
        stage = stack.enter_context(directory(ROOT.parent))
        paths = {n:opened(stack,n,row['nested'])[:2] for n,row in pairs.items() if only in (None,n)}
        stats = [os.fstat(fd) for fd in [native,stage,root,*[item[1] for item in paths.values()]]]
        need(len({s.st_ino for s in stats}) == len(stats) and len({s.st_dev for s in stats}) == 1,
             'aliased directory or different filesystem')
        work = {n:inspect(path,fd,pairs[n],action) for n,(path,fd) in paths.items()}
        rows = [pairs[n]['files'][leaf] for n,leaves in work.items() for leaf in leaves]
        if apply:
            fs = os.fstatvfs(stage)
            field = 'bytes' if action == 'restore' else 'packed_bytes'
            need(not rows or (len(rows) < fs.f_favail and
                 sum((row[field]+fs.f_frsize-1)//fs.f_frsize for row in rows) < fs.f_bavail),
                 'insufficient space')
            for n,(path,fd) in paths.items():
                if work[n] or os.fstat(fd).st_mtime_ns != pairs[n]['mtime_ns']:
                    update(path,fd,stage,pairs[n],work[n],action)
                need(not inspect(path,fd,pairs[n],action,post=True), 'incomplete operation')
        return dict(action=action,applied=apply,sha256=checksum,pairs=len(paths),
                    files_to_change=len(rows),raw_bytes=sum(r['bytes'] for r in rows),
                    packed_bytes=sum(r['packed_bytes'] for r in rows),**FLAGS)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action',choices=('plan','retire','verify','restore'))
    parser.add_argument('--sha256')
    parser.add_argument('--only')
    parser.add_argument('--exclude',action='append',default=[])
    parser.add_argument('--apply',action='store_true')
    args = parser.parse_args()
    sys.stdout.buffer.write(encode(execute(args.action,args.sha256,args.only,args.apply,args.exclude))+b'\n')
