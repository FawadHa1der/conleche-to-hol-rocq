#!/usr/bin/env python3
"""Read-only verifier for one local sparse layer over historical-checkout-v2.

Run at the repository root with no Git writer or proof/storage job active.
--rules prints only the proposed patterns. It is not a verification result.
Default checks v2 with the proposed payloads materialized. --sparse checks
the extension including any --restore-path exceptions. Use exact manifest
paths for partial recovery. Every original payload stays covered by the check.
No command alters the index, working tree or rules.
"""
import argparse
from contextlib import nullcontext
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys

import selection as policy
from selection import (REFERENCE, V2, clean, git, git_call, local_file, need, oid,
                       prior_rules, small, unique)

EVIDENCE = policy.EVIDENCE + '/'
BLOCK = 1024 * 1024


def hexdigits(value, size):
    return type(value) is str and len(value) == size and bool(re.fullmatch('[0-9a-f]+', value))


def selection(raw, pin):
    need(hexdigits(pin, 64) and sha256(raw).hexdigest() == pin, 'manifest SHA256')
    data = json.loads(raw.decode('utf-8'), object_pairs_hook=unique)
    need(type(data) is dict and set(data) == {'reference', 'bytes', 'files'}
         and data['reference'] == REFERENCE and type(data['bytes']) is int
         and type(data['files']) is list and data['files'], 'manifest schema')
    result = {}
    for row in data['files']:
        need(type(row) is dict and set(row) == {'path', 'oid', 'bytes', 'sha256'}
             and type(row['path']) is str and type(row['bytes']) is int
             and row['bytes'] > 0 and hexdigits(row['oid'], 40)
             and hexdigits(row['sha256'], 64), 'payload schema')
        name = row['path']
        need(policy.eligible(name), 'out of scope ' + name)
        need(name not in result, 'duplicate path ' + name)
        result[name] = row
    need(list(result) == sorted(result) and sum(x['bytes'] for x in result.values()) == data['bytes'],
         'unsorted paths or wrong total')
    return result


def extend(raw, old, files):
    need(not old.intersection(files), 'already sparse')
    return raw + b''.join(('!/' + p + '\n').encode('ascii') for p in sorted(files))


def missing(name):
    path = Path.cwd()
    for component in Path(name).parts:
        path = path / component
        try:
            mode = path.lstat().st_mode
        except FileNotFoundError:
            return
        need(stat.S_ISDIR(mode), 'unexpected sparse path or alias ' + str(path))
    raise ValueError('sparse file exists ' + name)


def line(*args):
    raw = git(*args)
    need(raw.endswith(b'\n') and raw.count(b'\n') == 1, 'unexpected Git response')
    return os.fsdecode(raw[:-1])


def baseline():
    need(line('rev-parse', '--show-toplevel') == str(Path.cwd()) == str(policy.ROOT),
         'run at the reviewed repository root')
    clean()
    head = line('rev-parse', '--verify', 'HEAD^{commit}')
    need(hexdigits(head, 40), 'HEAD')
    git('merge-base', '--is-ancestor', REFERENCE, head)
    old = small(V2)
    need(old == git('cat-file', 'blob', REFERENCE + ':' + V2), 'unverified v2 rules')
    return head, old, prior_rules(old)


def nul(raw):
    need(raw.endswith(b'\0'), 'unterminated Git records')
    return raw[:-1].split(b'\0')


def tree(raw, expected):
    found = {}
    for row in nul(raw):
        head, name = os.fsdecode(row).split('\t', 1)
        mode, kind, actual = head.split()
        need(name in expected and name not in found and (mode, kind) == ('100644', 'blob'),
             'unexpected Git tree entry ' + name)
        found[name] = actual
    need(found == expected, 'Git tree does not match manifest')


def trees(head, wanted):
    names = sorted(wanted)
    for start in range(0, len(names), 128):
        part = {p: wanted[p] for p in names[start:start + 128]}
        for rev in (REFERENCE, head):
            tree(git('ls-tree', '-r', '-z', '--full-tree', rev, '--', *part), part)


def index(raw, wanted, skipped):
    flags, paths = set(), set()
    for row in nul(raw):
        part, path = os.fsdecode(row).split('\t', 1)
        flag, mode, actual, stage = part.split()
        need(stage == '0' and flag in ('H', 'S') and mode != '040000'
             and path not in paths, 'unsafe index entry ' + path)
        paths.add(path)
        if flag == 'S':
            flags.add(path)
        if path in wanted:
            need(mode == '100644' and wanted[path] == actual, 'changed index entry ' + path)
    need(wanted.keys() <= paths and flags == skipped, 'selected paths missing or different skip roster')
    return paths


def coverage(raw, expected):
    visible = [os.fsdecode(p) for p in nul(raw)]
    need(len(visible) == len(expected) and set(visible) == expected, 'collateral sparse matches')


def split(files, restored):
    # The original signed-off selection remains intact even during a partial rollback.
    keep = set(restored)
    need(len(keep) == len(restored) and keep <= files.keys(), 'duplicate or foreign recovery path')
    return set(files) - keep


def publications(files):
    bound = {}
    for path, row in files.items():
        need(policy.publication(path, row, bound), 'no independent publication ' + path)
    return bound


def state(old, proposed, prior, files, candidate, sparse, hidden):
    need(line('config', '--bool', '--get', 'core.sparseCheckout') == 'true'
         and line('config', '--bool', '--get', 'core.sparseCheckoutCone') == 'false',
         'expected active non-cone checkout')
    control = line('rev-parse', '--git-path', 'info/sparse-checkout')
    need(small(control) == (proposed if sparse else old), 'wrong active rules')
    need(small(candidate) == proposed and small(V2) == old, 'wrong candidate or v2 rules')
    wanted = {p: row['oid'] for p, row in files.items()}
    wanted[V2] = oid(old)
    wanted.update(publications(files))
    skipped = prior.union(hidden) if sparse else prior
    paths = index(git('ls-files', '--sparse', '-v', '-s', '-z'), wanted, skipped)
    tracked = b''.join(os.fsencode(path) + b'\0' for path in sorted(paths))
    for path, excluded in ((V2, prior), (candidate, prior.union(hidden))):
        raw = git('sparse-checkout', 'check-rules', '-z', '--no-cone', '--rules-file',
                  str(Path(path).absolute()), data=tracked)
        coverage(raw, paths - excluded)
    for path in sorted(skipped):
        missing(path)
    return wanted


def compare(source, row, materialized):
    name, size = row['path'], row['bytes']
    header = ('%s blob %d\n' % (row['oid'], size)).encode('ascii')
    need(source.readline(len(header) + 1) == header, 'wrong Git object header ' + name)
    blob, digest = sha1(b'blob %d\0' % size), sha256()
    left = size
    while left:
        data = source.read(min(BLOCK, left))
        need(data, 'short blob ' + name)
        if materialized is not None:
            need(materialized.read(len(data)) == data, 'working bytes differ ' + name)
        left -= len(data)
        blob.update(data)
        digest.update(data)
    need(source.read(1) == b'\n' and blob.hexdigest() == row['oid']
         and digest.hexdigest() == row['sha256'], 'Git blob digest or framing ' + name)
    if materialized is not None:
        need(materialized.read(1) == b'', 'long working copy ' + name)


def objects(files, hidden):
    # Stream one raw object per request. No shell, extraction or archive filters.
    with subprocess.Popen(**git_call('cat-file', '--batch'), stdin=subprocess.PIPE) as proc:
        try:
            for name, row in files.items():
                local = nullcontext(None) if name in hidden else local_file(name, payload=True)
                with local as stream:
                    proc.stdin.write((row['oid'] + '\n').encode('ascii'))
                    proc.stdin.flush()
                    compare(proc.stdout, row, stream)
            proc.stdin.close()
            need(proc.stdout.read(1) == b'' and proc.wait() == 0, 'Git object stream failure')
        except BaseException:
            if proc.poll() is None:
                proc.kill()
            raise


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--manifest', type=Path, required=True)
    parser.add_argument('--sha256', required=True, help='independently pinned manifest SHA256')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--rules', action='store_true')
    mode.add_argument('--sparse', action='store_true')
    parser.add_argument('--rules-file', type=Path)
    parser.add_argument('--restore-path', action='append', default=[], metavar='EXACT_PATH',
                        help='repeat for each v3 payload to leave visible in the proposed layer')
    args = parser.parse_args()
    need(not args.rules or args.rules_file is None, 'do not supply --rules-file with --rules')
    files = selection(small(args.manifest), args.sha256)
    head, old, prior = baseline()
    hidden = split(files, args.restore_path)
    need(not prior.intersection(files), 'manifest overlaps v2 paths')
    proposed = extend(old, prior, hidden)
    if args.rules:
        sys.stdout.buffer.write(proposed)
        return
    candidate = args.rules_file or args.manifest.with_name('rules.txt')
    if not args.sparse:
        _, refs = policy.inherited()
        need(not any(policy.referenced(p, refs) for p in files), 'protected predecessor reference')
    want = state(old, proposed, prior, files, candidate, args.sparse, hidden)
    trees(head, want)
    objects(files, hidden if args.sparse else set())
    need(baseline() == (head, old, prior) and state(old, proposed, prior, files, candidate, args.sparse, hidden) == want
         and selection(small(args.manifest), args.sha256) == files, 'changed verification state')
    print(json.dumps(dict(reference=REFERENCE, head=head, manifest_sha256=args.sha256,
                          rules_sha256=sha256(proposed).hexdigest(),
                          previous_rules_sha256=sha256(old).hexdigest(), sparse=args.sparse,
                          files=len(files), bytes=sum(r['bytes'] for r in files.values()),
                          proposed_hidden=len(hidden), restored_paths=sorted(args.restore_path),
                          proposed_bytes=sum(files[p]['bytes'] for p in hidden),
                          skipped=len(prior) + (len(hidden) if args.sparse else 0),
                          proof_acceptance=False, full_port_complete=False), sort_keys=True))


if __name__ == '__main__':
    main()
