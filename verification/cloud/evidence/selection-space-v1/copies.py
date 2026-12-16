"""Reclaim only large evidence copies in the optional initial fetch snapshot."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess

ROOT = Path(__file__).resolve().parents[4]
PRE = Path('/workspace/.proof-native/recovery/selection')
TREE = Path('verification/cloud/evidence')
HEAD = 'f5a5a0aee27ec768e870dc6d6ed90b0bcd46a905'


def need(ok, name):
    if not ok:
        raise ValueError(name)


def read(p):
    before = p.lstat()
    need(p.resolve() == p and stat.S_ISREG(before.st_mode) and before.st_nlink == 1, p)
    raw = p.read_bytes()
    now = p.lstat()
    need((before.st_ino, before.st_size, before.st_mtime_ns) ==
         (now.st_ino, len(raw), now.st_mtime_ns), p)
    return raw, before


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('action', choices=['inventory','release','restore'])
    cli.add_argument('--index-sha256')
    args = cli.parse_args()
    inventory = args.action == 'inventory'
    if inventory:
        paths = [p.relative_to(PRE) for p in sorted((PRE / TREE).rglob('*'))
                 if p.is_file() and p.stat().st_size >= 1024**2]
        expected = None
    else:
        data = Path(__file__).with_name('index.json').read_bytes()
        need(hashlib.sha256(data).hexdigest() == args.index_sha256, 'index digest')
        expected = json.loads(data)
        paths = list(map(Path, expected['files']))
    need(paths and len(paths) == len(set(paths)), 'empty or repeated')
    tree = subprocess.check_output(['git','ls-tree','-rz',HEAD,'--',str(TREE)], cwd=ROOT)
    git = {}
    for line in tree.split(b'\0')[:-1]:
        meta, name = line.split(b'\t',1)
        git[name.decode()] = meta.split()
    index = {}
    for name in paths:
        key = str(name)
        need(name.is_relative_to(TREE) and '..' not in name.parts and key in git, key)
        mode, kind, oid = git[key]
        need(kind == b'blob' and mode == b'100644', key)
        raw, _ = read(ROOT / name)
        need(hashlib.sha1(b'blob %d\0' % len(raw) + raw).hexdigest() == oid.decode(), key)
        need(len(raw) >= 1024**2, key)
        target = PRE / name
        need(target.parent.resolve() == target.parent, key)
        row = dict(size=len(raw), sha256=hashlib.sha256(raw).hexdigest(), blob=oid.decode())
        if args.action == 'restore' and not target.exists():
            row.update({k:expected['files'][key][k] for k in ['mode','mtime_ns']})
        else:
            copy, st = read(target)
            need(raw == copy, key)
            row.update(mode=stat.S_IMODE(st.st_mode), mtime_ns=st.st_mtime_ns)
            del copy
        need(row['mode'] in (0o600,0o644), key)
        index[key] = row
    report = dict(commit=HEAD, files=index, total_bytes=sum(r['size'] for r in index.values()),
                  proof_acceptance=False, full_port_complete=False)
    if inventory:
        print(json.dumps(report, indent=2))
        return
    need(report == expected, 'changed snapshot')
    for key, row in index.items():
        dst = PRE / key
        raw, _ = read(ROOT / key)
        need(hashlib.sha256(raw).hexdigest() == row['sha256'], key)
        if args.action == 'release':
            copy, st = read(dst)
            need(copy == raw and st.st_mtime_ns == row['mtime_ns'] and
                 dst.lstat().st_ino == st.st_ino, key)
            dst.unlink()
        elif not dst.exists():
            with dst.open('xb') as f:
                f.write(raw)
            dst.chmod(row['mode'])
            os.utime(dst, ns=(row['mtime_ns'], row['mtime_ns']))
            need(read(dst)[0] == raw, key)
    print(args.action, len(index), report['total_bytes'], 'full_port_complete=false')


if __name__ == '__main__':
    main()
