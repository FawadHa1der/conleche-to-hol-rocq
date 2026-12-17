"""Find historical Git archive copies outside the HOL predecessor inputs.

Only reports eligible paths. This never changes the index or working tree.
Run with the proof and Git writers idle from a clean checkout. Confirm the
exact new predecessor recipe separately before launching a replay.
"""
from collections import Counter
from contextlib import contextmanager
from hashlib import sha1, sha256, file_digest
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys

ROOT = Path('/workspace/conleche-to-hol-rocq')
NATIVE = ROOT.parent / '.proof-native'
EVIDENCE = 'verification/cloud/evidence'
REFERENCE = '9c212b481d8759f23676e7982dffb4cb6d48456c'
V2 = EVIDENCE + '/historical-checkout-v2/rules.txt'
V1_PIN = '970b3ae92fcca0152540a83d88f04d0c6f3efe9d5e1c943aa9ec4df26fe2b756'
PATTERN = re.compile(r'verification/cloud/evidence/([A-Za-z0-9][A-Za-z0-9._-]*)/'
                     r'([A-Za-z0-9][A-Za-z0-9._-]*\.(?:tar\.gz|tar\.zst|retry\.xz))')
HISTORY = (
    ('hol-linux-remaining100-v3', 'remaining100',
     'd3a0cc9c2f831a95e78e5799b311d1cea327546d62966d8c177b2bbac6ea671b'),
    ('hol-linux-stage2-single-v5', 'stage2',
     '6a445fab5ecfa5f3a8508993cdea4f34048fac7c0289f87c4598b85b8ffb1e2c'),
    ('hol-linux-stage3-single-v1', 'stage3',
     '23400cbb1f3be998b44301a236066e42108708f392c10707d9f6409a8a7ff052'),
    ('hol-linux-knot-65-110-v9', 'knot',
     'a3eb0eed1d24e52fc251588e99aacf10ea75001143276c0e506bf526ea64efd9'),
    ('hol-rows-111-166-v8', 'knot',
     '8e91b39bb52c303eba1396aed8ce5109a92756a958764db0f1b052b6206dea5d'),
    ('hol-rows-167-197-v1', 'knot',
     'cb7287bd77aded3dd06820bf6d632b49c5901aa2b51948050818a8493d47ad42'),
    ('hol-rows-198-286-v1', 'knot',
     '393bc17bfa040b60ead8c8c66f15d27a26a32aeabd54d6f59d3fb0788c6e8997'),
    ('hol-rows-287-355-v1', 'knot',
     '6678900ac8cec6c160f8d8a75868e00751561d67a6781ef590057d9e3f3a3366'),
    ('hol-rows-356-567-v2', 'knot',
     '2b313825a8239a44d9a581de83a55e59905d23f9dd123d8629761f973fc0ea24'),
    ('hol-rows-568-715-v3', 'knot',
     '2ccf0a4f2f74b9090a6226f0c29f436783bd02f9f6f00b2618803b7ff1c8713c'),
    ('hol-rows-716-1001-v3', 'knot',
     '6468eabf79dc25d1e1b5543dab689dce5bbf4feaf40f57b432cab49a39cdf3e1'),
    ('hol-rows-1002-1128-v3', 'knot',
     '8e532ac66afcc1723dc8dbab13a9f77e9c2a849a7c10a5fc3eeff5c94027366d'),
)
PROTECTED = frozenset(name for name, _, _ in HISTORY) | {
    'agua-pending-erec-suffix-v4', 'agua-worker-call-audit-v1', 'agua-worker-nstr-entry-v5',
    'x64-rom-eq-return-v3', 'main-stop-contention-v1', 'main-stop-contention-kernel-v1',
    'agua-worker-pins-build-v3',
}
DENY = ('hol-rows-568-715-v3', 'hol-rows-716-1001-v3', 'hol-rows-1002-1128-v3',
        'agua-worker-presize-', 'agua-worker-sum-focus',
        'hol-rows-1129-', 'hol-rows-1351-', 'hol-rows-1364-', 'hol-rows-1393-',
        'hol-rows-1405-', 'hol-anyfuel-', 'hol-graph-', 'hol-remaining100-completed-',
        'historical-checkout-', 'hol-split-', 'hol-joined-', 'hol-history-')


def need(condition, message):
    if not condition:
        raise ValueError(message)


def prior_rules(raw):
    # The complete v2 file must also match the reference Git object in both callers.
    lines = raw.splitlines(keepends=True)
    need(len(lines) == 149 and sha256(b''.join(lines[:141])).hexdigest() == V1_PIN,
         'v2 rule count or v1 prefix')
    names = set()
    for line in lines[1:]:
        need(re.fullmatch(rb'!/[A-Za-z0-9._/-]+\n', line), 'nonliteral previous rule')
        names.add(line[2:-1].decode('ascii'))
    need(len(names) == 148, 'duplicate historical rule')
    return names


def eligible(path):
    match = PATTERN.fullmatch(path)
    if not match:
        return False
    folder = match[1].lower()
    return folder not in PROTECTED and not folder.startswith(DENY)


def unique(items):
    obj = dict(items)
    need(len(obj) == len(items), 'duplicate JSON key')
    return obj


def oid(raw):
    return sha1(b'blob %d\0' % len(raw) + raw).hexdigest()


def signature(info):
    return (info.st_dev, info.st_ino, info.st_mode, info.st_nlink, info.st_size,
            info.st_uid, info.st_gid, info.st_mtime_ns, info.st_ctime_ns)


@contextmanager
def local_file(path, payload=False):
    path = Path(path).absolute()
    before = path.lstat()
    need(path.resolve(strict=True) == path and stat.S_ISREG(before.st_mode)
         and before.st_nlink == 1 and (not payload or (
             before.st_size > 0 and not before.st_mode & 0o7111 and
             before.st_uid == os.geteuid() and before.st_gid == os.getegid())),
         'unsafe or aliased local file ' + str(path))
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC | os.O_NONBLOCK |
                 (os.O_NOATIME if payload else 0))
    with os.fdopen(fd, 'rb') as stream:
        expected = signature(before)
        need(signature(os.fstat(fd)) == expected, 'different opened file ' + str(path))
        if payload:
            need(not os.listxattr(fd), 'extended metadata on ' + str(path))
        yield stream
        need(signature(os.fstat(fd)) == signature(path.lstat()) == expected
             and path.resolve(strict=True) == path, 'file changed during check ' + str(path))


def small(path):
    with local_file(path) as stream:
        need(os.fstat(stream.fileno()).st_size <= 16 << 20, 'oversized metadata')
        return stream.read()


def git_call(*args):
    # No replacement object, lazy fetch, fsmonitor hook, optional index refresh
    # or implicit environment override of repository, index or object paths.
    env = {k: v for k, v in os.environ.items() if not k.startswith('GIT_')}
    env.update(GIT_NO_LAZY_FETCH='1', GIT_ALLOW_PROTOCOL='', GIT_OPTIONAL_LOCKS='0',
               GIT_TERMINAL_PROMPT='0', LC_ALL='C')
    return dict(args=['git', '--no-replace-objects', '-c', 'core.fsmonitor=false', *args],
                env=env, stdout=subprocess.PIPE)


def git(*args, data=None):
    return subprocess.run(**git_call(*args), input=data, check=True).stdout


def read(path, pin):
    with local_file(path, payload=True) as stream:
        data = stream.read()
    need(sha256(data).hexdigest() == pin, 'changed ' + str(path))
    return json.loads(data, object_pairs_hook=unique)


def extra_paths(paths, values):
    # Record possible Git paths even if a command used relative spellings.
    for item in values:
        need(isinstance(item, str), 'non-string path')
        if item.startswith('--') and '=' in item:
            item = item.split('=', 1)[1]
        if not item.endswith(('.tar.gz', '.tar.zst', '.retry.xz')):
            continue
        path = Path(item)
        paths.add(path.name if not path.is_absolute() else str(path))
        target = (ROOT / path).resolve()
        if target.is_relative_to(ROOT):
            paths.add(target.relative_to(ROOT).as_posix())


def inherited(history=HISTORY, base=NATIVE):
    reports, paths = {}, set()
    for name, tag, pin in history:
        build = base / name
        result = read(build / (tag + '-result.json'), pin)
        commands = result['commands']
        need(commands and len({c['attempt'] for c in commands}) == len(commands), 'command inventory')
        extra_paths(paths, result.get('inputs', {}))
        refs = 0
        for entry in commands:
            attempt = Path(entry['attempt'])
            evidence = (base / 'hol-linux-remaining100-evidence-v3'
                        if tag == 'remaining100' else build / 'evidence')
            need(attempt.parent == evidence, 'foreign predecessor attempt')
            receipt = read(attempt / 'receipt.json', entry['receipt_sha256'])
            need(receipt['exit_code'] == 0 and receipt['failure'] is None and
                 receipt['status'] == entry['status'] == 'command_passed_not_proof_accepted' and
                 receipt['command'] == entry['command'] and receipt['outputs'] == entry['outputs'] and
                 receipt['cwd'] == entry['cwd'] and
                 set(receipt['expected_outputs']) == set(receipt['outputs']), 'unverified command')
            for values in (receipt['command'], receipt['inputs'], receipt['outputs'],
                           receipt['expected_outputs']):
                extra_paths(paths, values)
            refs += len(receipt['inputs'])
        reports[name] = dict(result=pin, commands=len(commands), inputs=refs)
    return reports, paths


BASE_SHA = 'ef2d3892f4c04ea05c42c2ee6833526ab3d5af101e9456884374b5084a321a6e'
EARLY = {'agua-pending-erec-suffix-v'+str(i) for i in range(5, 10)}


def publication(path, row, bindings=None):
    """Require an independent digest. Missing legacy comparisons stay materialized."""
    target = ROOT / path
    def read_bound(file):
        data = small(file)
        if bindings is not None:
            name, pin = file.relative_to(ROOT).as_posix(), oid(data)
            need(bindings.setdefault(name, pin) == pin, 'publication changed ' + name)
        return data
    def record(file):
        return json.loads(read_bound(file), object_pairs_hook=unique)
    side = target.with_suffix(target.suffix + '.sha256')
    if os.path.lexists(side):
        first, rest = read_bound(side).decode().strip().split(None, 1)
        need(first == row['sha256'] and rest in (target.name, path, str(target)), 'sidecar ' + path)
        return 'sidecar'
    if re.fullmatch(r'compiled-\d+-\d+\.tar\.gz', target.name):
        meta = target.parent / (target.name.removesuffix('.tar.gz') + '.json')
        if os.path.lexists(meta):
            doc = record(meta)
            need(doc['file'] == target.name and doc['sha256'] == row['sha256'] and
                 doc['proof_acceptance'] is False and doc['full_port_complete'] is False,
                 'wrong batch manifest ' + path)
            return 'batch'
    if target.name != 'build.retry.xz':
        return None
    saved = target.parent / 'verify.json'
    archive = target.parent / 'archive.json'
    summary = ROOT / EVIDENCE / 'rocq-retry-archive-v1/summary.json'
    if os.path.lexists(saved):
        doc, method = record(saved), 'retry'
    elif target.parent.name in EARLY and os.path.lexists(summary):
        data = record(summary)
        need(data['base_sha256'] == BASE_SHA and data['proof_acceptance'] is False and
             data['full_port_complete'] is False and len(data['retries']) == len(EARLY) and
             {r['build'] for r in data['retries']} == EARLY, 'wrong legacy retry selection')
        doc, = [r for r in data['retries'] if r['build'] == target.parent.name]
        if 'full_archive_equal' not in doc or 'compared' not in doc:
            return None
        need(doc['full_archive_equal'] is True, 'unequal legacy archive')
        method = 'legacy-summary'
    elif os.path.lexists(archive):
        doc = record(archive)
        if 'compared' not in doc or 'base_sha256' not in doc:
            return None
        method = 'legacy-archive'
    else:
        return None
    if method.startswith('legacy-') and not {
            'build', 'archive_sha256', 'proof_acceptance', 'full_port_complete'} <= doc.keys():
        return None
    need(doc['build'] == target.parent.name and doc['archive_sha256'] == row['sha256'] and
         doc.get('base_sha256', BASE_SHA) == BASE_SHA and doc['compared'] is True and
         doc['proof_acceptance'] is False and doc['full_port_complete'] is False,
         'wrong retry verification ' + path)
    if method.startswith('legacy-') and 'archive_bytes' not in doc:
        return None
    need(type(doc['archive_bytes']) is int and doc['archive_bytes'] == row['bytes'],
         'wrong retry size ' + path)
    return method


def referenced(path, refs):
    return path in refs or str(ROOT/path) in refs or Path(path).name in refs


def choose(entries, refs, diagnostics=None, bindings=None):
    files, sources, unbound = [], Counter(), []
    for path, (mode, blob) in sorted(entries.items()):
        if not eligible(path) or referenced(path, refs):
            continue
        need(mode == '100644', path)
        with local_file(ROOT / path, payload=True) as stream:
            st = os.fstat(stream.fileno())
            digest = file_digest(stream, 'sha256').hexdigest()
        row = dict(path=path, oid=blob, bytes=st.st_size, sha256=digest)
        pub = {}
        method = publication(path, row, pub)
        if method:
            files.append(row)
            sources[method] += 1
            if bindings is not None:
                for key, h in pub.items():
                    need(bindings.setdefault(key, h) == h, 'publication changed ' + key)
            if diagnostics is not None:
                diagnostics[path] = dict(mode=stat.S_IMODE(st.st_mode), uid=st.st_uid, gid=st.st_gid,
                                         atime_ns=st.st_atime_ns, mtime_ns=st.st_mtime_ns,
                                         allocated_bytes=st.st_blocks*512)
        else:
            unbound.append(path)
    return files, sources, unbound


def clean():
    flags = ('--no-ext-diff', '--no-textconv', '--exit-code', '--quiet')
    git('diff', *flags, '--cached', 'HEAD', '--')
    git('diff', *flags, '--')


def main():
    need(Path.cwd() == ROOT, 'wrong checkout')
    git('merge-base', '--is-ancestor', REFERENCE, 'HEAD')
    clean()
    entries = {}
    for row in git('ls-tree', '-rz', REFERENCE, '--', EVIDENCE).rstrip(b'\0').split(b'\0'):
        raw, path = row.decode().split('\t', 1)
        mode, kind, oid = raw.split()
        need(kind == 'blob' and path not in entries, path)
        entries[path] = mode, oid
    old = small(V2)
    need(old == git('cat-file', 'blob', REFERENCE + ':' + V2), 'unverified v2 rules')
    prior = prior_rules(old)
    reports, refs = inherited()
    diagnostics, bindings = {}, {}
    files, sources, unbound = choose(entries, refs | prior, diagnostics, bindings)
    need(all(entries.get(k) == ('100644', h) for k, h in bindings.items()),
         'publication absent from reference or changed')
    clean()
    sizes = Counter()
    for row in files:
        sizes[row['path'].split('/')[3].split('-')[0]] += row['bytes']
    selected = dict(reference=REFERENCE, bytes=sum(sizes.values()), files=files)
    need(files and len({row['path'] for row in files}) == len(files), 'empty or repeated')
    print(json.dumps(dict(predecessors=reports, archive_refs=sorted(refs),
                          candidate_bytes=sizes, files=len(files), total_bytes=selected['bytes'],
                          publications=sources, unbound_skipped=unbound,
                          original_metadata=diagnostics, publication_oids=bindings,
                          proof_acceptance=False, full_port_complete=False), indent=2), file=sys.stderr)
    print(json.dumps(selected, indent=2))


if __name__ == '__main__':
    main()
