"""Verify the exact historical Git blobs and materialized or sparse state.

Read-only. Run from the repository root with no concurrent Git writers.
The optional --rules output can be given to sparse-checkout check-rules.
"""
import argparse
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

os.environ['GIT_NO_LAZY_FETCH'] = '1'
HISTORY = 'db6cd6dce3830564f7f2febff3ead1a9b975dc90'
PARTS = 'verification/cloud/evidence/native-conagua-default-failure-preservation-v4/archive-parts-v4'
SPLIT = '28d2eece828f6bf0c66250170c22264dc883e39c89ece39eb07e97941f0f3e19'
ARCHIVE = 'e79e4888729ad43f964f114218020c89a99420da536fcbbdbb6fcdd0b90a670c'
LOG = re.compile(r'verification/logs/rocq-[a-zA-Z0-9_.-]+\.log')


def need(ok, message):
    if not ok:
        raise ValueError(message)


def git(*args, data=None):
    return subprocess.run(['git', '--no-replace-objects', *args], input=data,
                          stdout=subprocess.PIPE, check=True).stdout


def selection(ref):
    raw = git('ls-tree', '-r', '-l', '-z', ref, '--', 'verification/logs', PARTS)
    answer = {}
    for row in raw.rstrip(b'\0').split(b'\0'):
        head, path = row.decode().split('\t', 1)
        mode, kind, oid, size = head.split()
        if (LOG.fullmatch(path) and int(size) >= 1_000_000 or
                re.fullmatch(PARTS + r'/part-[0-9]{3}\.bin', path)):
            need((mode, kind) == ('100644', 'blob') and path not in answer, path)
            answer[path] = oid, int(size)
    sizes = [s for name, (_, s) in answer.items() if LOG.fullmatch(name)]
    need((len(sizes), sum(sizes)) == (115, 3195745250), 'changed logs')
    need(len(answer) == 140 and sum(s for _, s in answer.values()) == 4838752464,
         'unexpected inventory')
    return answer


def patterns(files):
    return ('/*\n' + ''.join('!/' + path + '\n' for path in sorted(files))).encode()


def inventory(files, sparse):
    # Check every indexed path so that no accidental exclusions are hidden.
    raw = git('ls-files', '-v', '-s', '-z')
    paths, skipped = set(), set()
    for row in raw.rstrip(b'\0').split(b'\0'):
        head, path = row.decode().split('\t', 1)
        flag, mode, oid, stage = head.split()
        need(stage == '0' and path not in paths and flag in ('H', 'S'), path)
        paths.add(path)
        if flag == 'S':
            skipped.add(path)
        if path in files:
            need((mode, oid) == ('100644', files[path][0]), 'index differs ' + path)
    need(files.keys() <= paths and skipped == (set(files) if sparse else set()),
         'other sparse selection, missing entry or wrong state')
    rule = Path(__file__).with_name('rules.txt')
    need(rule.read_bytes() == patterns(files), 'rule bytes differ')
    config = Path(os.fsdecode(git('rev-parse', '--git-path', 'info/sparse-checkout').rstrip()))
    if sparse:
        need(config.read_bytes() == rule.read_bytes() and not config.is_symlink(),
             'different active rules')
    else:
        # Git can keep a dormant patterns file after sparse-checkout disable.
        state = subprocess.run(['git','config','--bool','--get','core.sparseCheckout'],
                               stdout=subprocess.PIPE)
        need((state.returncode, state.stdout) in ((1,b''), (0,b'false\n')),
             'sparse checkout still active')
        need(not os.path.lexists(config) or (not config.is_symlink() and
             config.read_bytes() == rule.read_bytes()), 'other sparse configuration')
    visible = git('sparse-checkout', 'check-rules', '-z', '--no-cone', '--rules-file', str(rule),
                  data=b''.join(os.fsencode(p) + b'\0' for p in sorted(paths)))
    need(set(map(os.fsdecode, visible.rstrip(b'\0').split(b'\0'))) == paths - files.keys(),
         'rules match other paths')


def validate(files, sparse):
    raw = (Path(PARTS) / 'split-manifest.json').read_bytes()
    need(sha256(raw).hexdigest() == SPLIT, 'split manifest changed')
    split = json.loads(raw)
    parts = split['parts_in_concatenation_order']
    need(len(parts) == 25, 'part count')
    total = 0
    archived = sha256()
    hashes = {}
    for path, (oid, size) in sorted(files.items()):
        target = Path(path)
        if sparse:
            need(not os.path.lexists(path), 'unexpected working copy ' + path)
        else:
            need(target.is_file() and target.resolve() == target.absolute()
                 and target.stat().st_nlink == 1 and target.stat().st_size == size
                 and target.stat().st_mode & 0o777 in (0o600, 0o644), 'working tree metadata ' + path)
        raw = git('cat-file', 'blob', oid)
        need(len(raw) == size and sha1(b'blob %d\0' % size + raw).hexdigest() == oid, path)
        if not sparse:
            with target.open('rb') as f:
                for a in range(0, size, 1 << 20):
                    need(f.read(1 << 20) == raw[a:a+(1 << 20)], 'changed working bytes ' + path)
                need(f.read(1) == b'', 'unexpected tail')
        hashes[path] = sha256(raw).hexdigest()
        if not LOG.fullmatch(path):
            i = int(target.stem[-3:])
            part = parts[i]
            need(part['index'] == i and Path(part['path']).name == target.name and
                 part['offset'] == total and part['bytes'] == size and part['sha256'] == hashes[path],
                 'part integrity ' + path)
            archived.update(raw)
            total += size
    need(total == split['concatenation_bytes'] == 1643007214 and
         archived.hexdigest() == split['concatenation_sha256'] == ARCHIVE, 'archive integrity')
    return hashes


def main():
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    modes = p.add_mutually_exclusive_group()
    modes.add_argument('--rules', action='store_true')
    modes.add_argument('--sparse', action='store_true')
    args = p.parse_args()
    git('merge-base', '--is-ancestor', HISTORY, 'HEAD')
    files = selection(HISTORY)
    need(selection('HEAD') == files, 'selected history changed')
    if args.rules:
        sys.stdout.buffer.write(patterns(files))
        return
    inventory(files, args.sparse)
    hashes = validate(files, args.sparse)
    print(json.dumps(dict(history=HISTORY, files=len(files), bytes=sum(s for _, s in files.values()),
                          archive_sha256=ARCHIVE, sparse=args.sparse, sha256=hashes,
                          proof_acceptance=False, full_port_complete=False), indent=2))


if __name__ == '__main__':
    main()
