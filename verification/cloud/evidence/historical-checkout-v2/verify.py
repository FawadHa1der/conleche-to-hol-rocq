"""Verify a local sparse transition for two historical archives already stored in Git."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

here = Path(__file__).resolve().parent
previous = here.parent / 'historical-checkout-v1'
reference = 'a739cafb8fdc59e1e9028a28548904c1bcbc7026'
manifests = {
    'native-conleche-default-v1-actual/archive-manifest.json':
        '683710bfce401d687c92097fd510dc2f01db98f7ace5ca5affa0801a35f39174',
    'hol-completed-audit-portable-parts-v1/parts-manifest.json':
        '6ff66598601400587b53ed94e36ae3365fed1da3d11bb1a02664d7b8453273b9',
}


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git(*args, data=None):
    return subprocess.run(['git', '--no-replace-objects', *args], check=True, input=data,
                          stdout=subprocess.PIPE, env=dict(os.environ, GIT_NO_LAZY_FETCH='1')).stdout


def verify(sparse):
    git('merge-base', '--is-ancestor', reference, 'HEAD')
    first = (previous / 'rules.txt').read_bytes()
    need(sha(first) == '970b3ae92fcca0152540a83d88f04d0c6f3efe9d5e1c943aa9ec4df26fe2b756', 'old rules')
    old = {line[2:] for line in first.decode().splitlines()[1:]}
    added, records = {}, {}
    for name, key in manifests.items():
        manifest = Path('verification/cloud/evidence') / name
        raw = manifest.read_bytes()
        need(sha(raw) == key and raw == git('show', reference + ':' + str(manifest)) ==
             git('show', 'HEAD:' + str(manifest)), 'manifest ' + name)
        spec = json.loads(raw)
        full, size = hashlib.sha256(), 0
        for part in spec['parts']:
            target = manifest.parent / part['name']
            path = str(target)
            need(target.parent == manifest.parent and path not in added and path not in old, path)
            oid = git('rev-parse', reference + ':' + path).strip().decode()
            need(git('rev-parse', 'HEAD:' + path).strip().decode() == oid, 'changed path ' + path)
            blob = git('cat-file', 'blob', oid)
            need(sha(blob) == part['sha256'] and len(blob) == part['bytes'] and
                 hashlib.sha1(b'blob %d\0' % len(blob) + blob).hexdigest() == oid, 'blob ' + path)
            if sparse:
                need(not os.path.lexists(path), 'unexpected working copy ' + path)
            else:
                need(target.resolve(strict=True) == target.absolute() and target.is_file() and
                     target.stat().st_nlink == 1 and target.stat().st_mode & 0o111 == 0 and
                     target.read_bytes() == blob, 'working copy ' + path)
            full.update(blob)
            size += len(blob)
            added[path] = oid
        meta = spec.get('concatenation', {})
        need(size == spec.get('whole_archive_bytes', meta.get('bytes')) and
             full.hexdigest() == spec.get('whole_archive_sha256', meta.get('sha256')), name)
        records[name] = dict(bytes=size, sha256=full.hexdigest())
    need(len(added) == 8 and sum(v['bytes'] for v in records.values()) == 409924118, 'scope')
    paths, skipped = set(), set()
    for row in git('ls-files', '-v', '-s', '-z').rstrip(b'\0').split(b'\0'):
        head, path = row.decode().split('\t', 1)
        flag, mode, oid, stage = head.split()
        need(flag in ('H', 'S') and stage == '0' and path not in paths, path)
        paths.add(path)
        if flag == 'S':
            skipped.add(path)
        if path in added:
            need(mode == '100644' and oid == added[path], 'index ' + path)
    all_skipped = old | added.keys()
    need(all_skipped <= paths and skipped == (all_skipped if sparse else old), 'skip roster')
    rules = (here / 'rules.txt').read_bytes()
    need(rules == first + ''.join('!/' + name + '\n' for name in sorted(added)).encode(), 'rules')
    current = Path(os.fsdecode(git('rev-parse', '--git-path', 'info/sparse-checkout').rstrip()))
    need(not current.is_symlink() and current.read_bytes() == (rules if sparse else first), 'local config')
    visible = git('sparse-checkout', 'check-rules', '-z', '--no-cone', '--rules-file', str(here/'rules.txt'),
                  data=b''.join(os.fsencode(p)+b'\0' for p in sorted(paths)))
    need(set(map(os.fsdecode,visible.rstrip(b'\0').split(b'\0'))) == paths - all_skipped, 'other matches')
    print(json.dumps(dict(reference=reference, additional=added, archives=records,
                          skipped=len(skipped), proof_acceptance=False, full_port_complete=False), indent=2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--sparse', action='store_true')
    verify(parser.parse_args().sparse)
