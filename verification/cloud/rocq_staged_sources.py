"""Reversible storage of redundant staged Rocq sources in superseded retries.

Run only on idle builds. Plan from complete source trees, commit PLAN, then
pin its SHA256 for every action. Updates are dry runs without --apply.
Restore sources before inspecting historical coqdep inputs, recovering any
object cache for that build, or reusing the directory as an origin.
Generations 3 and 4 also require the published recovery indexes. No object data or cache is read.
After an interruption run restore to completion before resuming retirement.
The default generation 1 retains its original plan and commands. For the
27 earlier Agua retries use --generation 2 on every action and save the
plan in verification/cloud/evidence/rocq-staged-sources-v2/plan.json.

Use --generation 3 for the 32 further compact retries and --generation 4
for the 21 historical full archives. Each has a separate committed plan.

    python3 -B verification/cloud/rocq_staged_sources.py plan > verification/cloud/evidence/rocq-staged-sources-v1/plan.json
    python3 -B verification/cloud/rocq_staged_sources.py retire --sha256 DIGEST
    python3 -B verification/cloud/rocq_staged_sources.py retire --sha256 DIGEST --apply
    python3 -B verification/cloud/rocq_staged_sources.py restore --sha256 DIGEST --apply
"""
import argparse
from contextlib import ExitStack
import fcntl
import gzip
import os
from pathlib import Path
import re
import secrets
import sys

from linux_job import DEFAULT_LOCK
import rocq_diagnostic_archive as retry
import rocq_startup_copies as copies
from rocq_diagnostic_archive import digest, directory, encode, need, parse
from rocq_refused_copies import BASE, EVIDENCE, FLAGS, committed, read_member, restore_one
from rocq_startup_copies import manifest_pins, matches, metadata, SHA256

PLAN = EVIDENCE / 'rocq-staged-sources-v1/plan.json'
BASE_ARCHIVE = EVIDENCE / 'agua-pending-erec-suffix-v4/build.tar.gz'
MANIFESTS = (
    '11f927c023d606d29f554a9906f19612a4e12b095f6bf9fdf6b4f33e249857b5',
    '58da41778b4a87c7b67eac5f09a739714e6222ecde61105fb0c142d442847500',
    '59fa1779310195d2d6dada3fb176c8037b17af062cb2b692c57650f81b502653',
    '69405f48ab04d03b9d17a2bf59dc4d1a5df1cd89eda2c566c4a17afc7055b95e',
    '7dcd3d45cbc26cf9e31faebc5a3ea4f972b6d180015552c8c6023f87afb1bf87',
    '94b38f67c6bba66670a3d39bc9d53e9e7f822d95d31c23dc0979424168c152db',
    'b4393b3f9d497291f197db02d2175e7b99259d09c9af06208be337b6eab5b459',
    'd80b490f2d98c0399c0acc4644e703a0b32ecaee778feac558749d245527cb76',
    'e57281b463f0c9542b72ee6facd71b0745540f45d9c668161260f4ada1b4b1fb',
)


PROTECTED = frozenset((
    'agua-worker-reader-audit-v1', 'agua-worker-copy-loop-v4', 'x64-rom-copy-loop-v9',
    'agua-worker-copy-loop-v7', 'x64-rom-copy-loop-v10', 'agua-worker-call-audit-v1',
))


# These batches were reviewed before manifest-based recovery. They remain
# reserved in manifest_pins. Bind the two original archive catalogs and the
# exact subset of closed Agua failures without adding a manifest override.
PLAN_V2 = EVIDENCE / 'rocq-staged-sources-v2/plan.json'
V2_ARCHIVES = 'da69931835e8a3f75439ff0fc07b56b830b440b8fa29d5c2dfad986df2083b1b'
V2_RECORDS = 'c2fd94184f710cb1a0bd2ef15be7b1407d09451612c0b254dc895a64bbbf7afc'
V2_EARLY = tuple(f'agua-pending-erec-suffix-v{i}' for i in range(5, 9))
V2_SUCCESS = 'agua-pending-erec-suffix-v9'
SUMMARY = 'rocq-retry-archive-v1/summary.json'


# Only trials already covered by the exact working-object recovery indexes
# are eligible. These two immutable lists are disjoint from generations 1/2,
# the direct audit origins, current diagnostics and original recovery parents.
NEW_MANIFESTS = {
    3: '170475b134914b3996525afaec44ebef747a64097bfff4cca6e516090f8eb7a4',
    4: '522bafb11d38cb25622d61fc98a9f63d9257f2838ac98b78e27552cb9d3100f4',
}
OLDER = {
    PLAN: 'f166955996697b86b344080d99886acd02a54440f91f13200c5cb7095680833e',
    PLAN_V2: '98cdc6ab22a076fdd892b69ebf5d1aec59ba8da50dd239f4500730b0dcc965c5',
}
OTHER_PROTECTED = frozenset(('agua-worker-nstr-entry-v5','x64-rom-eq-return-v3',
                             'agua-worker-list-stores-v2','agua-ordered-effects-v8',
                             'main-stop-acquired-v1','main-stop-cleanup-v9'))


def recent(generation):
    folder = EVIDENCE/f'rocq-staged-sources-v{generation}'
    record = parse(committed(folder/'manifest.json', NEW_MANIFESTS[generation]))
    trials = record['trials']
    old = set().union(*(parse(committed(k,v))['trials'] for k,v in OLDER.items()))
    need(record['schema'] == generation and trials and all(record[k] is False for k in FLAGS)
         and not trials.keys() & (PROTECTED | OTHER_PROTECTED | old)
         and set(record['prior']) == {r['object_index'] for r in trials.values()},
         'wrong manifest or protected origin')
    # Bind every historical time digest to the prior checked object index.
    # Never load a live object or require a private recovery store.
    for index,pin in record['prior'].items():
        raw = committed(EVIDENCE/index,pin)
        doc = parse(gzip.decompress(raw) if index.endswith('.gz') else raw)
        for name,row in trials.items():
            if row['object_index'] != index:
                continue
            need(copies.RETRY_NAME.fullmatch(name) and 'audit' not in name
                 and name in doc.get('copies',doc) and type(row['failed']) is bool
                 and SHA256.fullmatch(row['archive']), 'wrong superseded trial')
            if generation == 4:
                need(row['times'] == doc['times'][name], 'different historical timestamp digest')
                sidecar = committed(EVIDENCE/name/'build.tar.gz.sha256',row['publication'])
                need(sidecar.decode().split()[0] == row['archive'], 'wrong historical archive')
            else:
                key = SUMMARY if name == V2_SUCCESS else name+'/archive.json'
                summary = parse(committed(EVIDENCE/key,row['publication']))
                need(summary['base_sha256'] == retry.V4 and all(summary[k] is False for k in FLAGS),
                     'wrong retry summary')
                if name == V2_SUCCESS:
                    summary, = [r for r in summary['retries'] if r['build'] == name]
                    need(summary['compared'] is True and summary['full_archive_equal'] is True,
                         'unverified early trial')
                need(summary['build'] == name and summary['archive_sha256'] == row['archive']
                     and summary['reused'] == row['count']
                     and bool(summary['failed'] or summary['resource_stop']) == row['failed'],
                     'different trial summary')
        del doc,raw
    pins = {n:r['archive'] for n,r in trials.items()}
    need(len(set(pins.values())) == len(pins), 'duplicate trial archive')
    return folder/'plan.json', pins, trials


def historical(fd, tree, selected, action, spec, saved):
    # A tar may round nanosecond mtimes. The previous object index binds
    # the true times of ALL paths. Store just the selected source times in
    # this plan so a partial recovery can recheck that entire binding.
    actual, _ = retry.scan_fd(fd)
    if saved is not None:
        need(saved.keys() == selected.keys()
             and all(type(v) is int and 0 <= v < 2**63 for v in saved.values()),
             'wrong historical source times')
    for leaf in selected.keys() - actual.keys():
        need(saved is not None and action != 'plan', 'incomplete historical tree')
        item = tree[leaf]
        actual[leaf] = retry.Entry(item.mode,saved[leaf],item.data)
    copies.history_times(tree,actual,action,spec['times'])
    stamps = {leaf:actual[leaf].mtime for leaf in selected}
    need(saved is None or stamps == saved, 'different historical mtimes')
    for path,item in tree.items():
        stamp = actual[path].mtime if path else spec['times']['root_ns']
        tree[path] = retry.Entry(item.mode,stamp,item.data)
    for leaf in selected:
        selected[leaf][2] = stamps[leaf]
    return stamps


def roster_v2():
    pins = {}
    for batch in ('startup', 'branches'):
        catalog = copies.archive_pins(batch)
        for name in copies.BATCHES[batch]:
            if name in ('x64-main-read-local-v1', 'x64-main-read-local-v2'):
                continue
            need(copies.RETRY_NAME.fullmatch(name) and name.startswith('agua-')
                 and 'nstr-entry' not in name and name not in PROTECTED
                 and name not in (copies.origins.STARTUP, copies.origins.ORDERED,
                                  copies.origins.QUEUE, *copies.origins.AUDIT_ORIGINS),
                 'protected or invalid legacy origin')
            pin = catalog[name + '/build.retry.xz']
            need(SHA256.fullmatch(pin) and name not in pins and pin not in pins.values(),
                 'duplicate or invalid legacy retry')
            pins[name] = pin
    need(digest(encode(pins)) == V2_ARCHIVES, 'different legacy archive roster')

    # Four early trials have a single comparison record rather than
    # individual archive.json files. Validate it and every other record
    # against both the pinned digest and the corresponding Git blob.
    paths = {SUMMARY, *(n + '/archive.json' for n in pins if n not in V2_EARLY)}
    records = {}
    for path in sorted(paths):
        file = copies.origins.EV / path
        with directory(file.parent) as fd:
            records[path] = digest(copies.single_file(fd, file.name, 128 << 10))
    need(digest(encode(records)) == V2_RECORDS, 'changed legacy publication set')
    docs = {path:parse(committed(EVIDENCE / path, key)) for path,key in records.items()}
    summary = docs.pop(SUMMARY)
    early = {row['build']:row for row in summary['retries']}
    need(len(early) == len(summary['retries'])
         and set(early) == {*V2_EARLY, V2_SUCCESS}
         and set(pins).intersection(early) == set(V2_EARLY)
         and summary['base_sha256'] == retry.V4
         and all(summary[k] is False for k in FLAGS), 'invalid legacy summary')
    for name, pin in pins.items():
        if name in early:
            row = early[name]
            need(row['compared'] is True and row['full_archive_equal'] is True,
                 'unverified legacy comparison')
        else:
            row = docs[name + '/archive.json']
            need(row['base_sha256'] == retry.V4, 'wrong legacy base')
        need(row['build'] == name and row['archive_sha256'] == pin
             and all(row[k] is False for k in FLAGS)
             and (row['failed'] > 0 or row['resource_stop']), 'invalid legacy record')
    return pins


def roster():
    archives = {}
    for key in MANIFESTS:
        pins = parse(committed(EVIDENCE.parent / 'retry-manifests' / (key + '.json'), key))
        names, published = manifest_pins(key)
        need(names == tuple(sorted(pins)) and not PROTECTED.intersection(names)
             and published == {n + '/build.retry.xz': v for n, v in pins.items()},
             'protected origin or wrong manifest')
        for name, pin in pins.items():
            need(name not in archives and pin not in archives.values(), 'repeated retry')
            archives[name] = pin
    return archives


def sources(name, tree, spec=None):
    """The only eligible files are staged copies of successfully reused modules."""
    if spec is not None and name in copies.origins.TIMED_STOPS:
        report = committed(EVIDENCE/name/'timed-stop.json', copies.origins.TIMED_STOPS[name])
        retry.validate_interrupted(name,tree,report)
    else:
        retry.validate(name, tree)
    result = parse(tree['result.json'].data)
    expected = ('failed' if spec is None or spec['failed'] else 'compiled_diagnostic_not_kernel_checked')
    need(result['status'] == expected and result['compile_only'] is True
         and result['recursive_kernel_checked'] is False, 'not the selected closed diagnostic')
    root = BASE / name
    keep = set()
    for i, ref in enumerate(result['commands']):
        receipt = parse(tree[str(Path(ref['receipt']).relative_to(root))].data)
        need(receipt['cwd'] == str(root), 'different build root')
        if i in (3, 4):
            need(Path(receipt['command'][0]).name == 'coqdep', 'not a dependency report')
            continue
        keep.update(receipt['inputs'])
        keep.update(receipt['expected_outputs'])
    selected = {}
    for module in result['reused_modules']:
        leaf = module + '.v'
        if str(root / leaf) in keep:
            continue
        marker = parse(tree['compiled/' + module + '.json'].data)
        item = tree[leaf]
        need(re.fullmatch('[A-Za-z][A-Za-z0-9_]*', module)
             and marker['kind'] == 'reused_successful_linux_compile'
             and marker['source_sha256'] == digest(item.data), 'invalid staged source')
        selected[leaf] = [marker['source_sha256'], item.mode, item.mtime, len(item.data)]
    return selected


def validate_live(fd, tree, selected, action):
    # The archive has already passed complete receipt validation. Restore
    # only the selected gaps in memory, then require exact tree equality.
    actual, _ = retry.scan_fd(fd)
    missing = selected.keys() - actual.keys()
    need(action != 'plan' or not missing, 'incomplete original source set')
    for leaf in missing:
        actual[leaf] = tree[leaf]
    matches(tree, actual, action)
    for leaf in selected.keys() - missing:
        data, attrs, _ = read_member(fd, leaf)
        need(data == tree[leaf].data and attrs == selected[leaf][1:], 'source changed: ' + leaf)
    return missing


def inspect(name, fd, base, pin, action, spec=None, prior=None):
    full = base is None
    if full:
        root, tree = retry.read_base(committed(EVIDENCE/name/'build.tar.gz',pin))
    else:
        raw = committed(EVIDENCE / name / 'build.retry.xz', pin)
        root, tree = retry.decode(base, retry.V4, raw)
    need(root == name, 'different retry name')
    selected = sources(name, tree, spec)
    extra = {}
    if full:
        saved = None if prior is None else prior['source_times']
        extra['source_times'] = historical(fd,tree,selected,action,spec,saved)
    missing = validate_live(fd, tree, selected, action)
    # Bind all filenames, SHA256 digests, modes, mtimes and lengths compactly.
    row = dict(selection_sha256=digest(encode(selected)), count=len(selected),
               bytes=sum(r[-1] for r in selected.values()), **extra)
    if spec is not None:
        need(row['count'] == spec['count'] and row['bytes'] == spec['bytes'], 'wrong selection totals')
    pending = (selected.keys() - missing if action == 'retire' else
               missing if action == 'restore' else set())
    return row, tree, selected, pending


def attached(name, fd):
    with directory(BASE / name) as current:
        need(os.path.samestat(os.fstat(fd), os.fstat(current)), 'moved retry: ' + name)


def change(name, fd, staging, tree, selected, pending, retiring):
    stamp = tree[''].mtime
    try:
        for leaf in sorted(pending):
            item = tree[leaf]
            attrs = selected[leaf][1:]
            attached(name, fd)
            if retiring:
                data, current, sig = read_member(fd, leaf)
                need(current == attrs and data == item.data and
                     sig == retry.snapshot(os.stat(leaf, dir_fd=fd, follow_symlinks=False)),
                     'source changed before retirement: ' + leaf)
                os.unlink(leaf, dir_fd=fd)
            else:
                restore_one(staging, fd, leaf, attrs, item.data)
    finally:
        os.utime(fd, ns=(stamp, stamp))
        os.fsync(fd)
        if not retiring:
            os.fsync(staging)
    attached(name, fd)
    missing = validate_live(fd, tree, selected, 'check')
    need(missing == (set(selected) if retiring else set()), 'incomplete source update: ' + name)


def pending_summary(selected, pending):
    return len(pending), sum(selected[leaf][-1] for leaf in pending), digest(encode(sorted(pending)))


def roundtrip(native, mode, stamp):
    """Check restore metadata and no-replace rename on the same filesystem."""
    leaf = '.scratch-' + secrets.token_hex(16)
    data = b'Rocq staged source storage probe\n'
    attrs = [mode, stamp, len(data)]
    restore_one(native, native, leaf, attrs, data)
    payload, current, sig = read_member(native, leaf)
    need(current == attrs and payload == data and
         sig == retry.snapshot(os.stat(leaf, dir_fd=native, follow_symlinks=False)),
         'recovery probe changed')
    os.unlink(leaf, dir_fd=native)
    os.fsync(native)


def execute(action, checksum=None, apply=False, only=None, *, generation=1):
    need(type(generation) is int and generation in (1, 2, 3, 4), 'invalid generation')
    need(action in ('plan', 'retire', 'restore') and
         (not (checksum or apply or only) if action == 'plan'
          else isinstance(checksum, str) and SHA256.fullmatch(checksum)), 'invalid request')
    with ExitStack() as stack:
        parent = stack.enter_context(directory(DEFAULT_LOCK.parent))
        guard = stack.enter_context(os.fdopen(os.open(DEFAULT_LOCK.name, retry.READ, dir_fd=parent), 'rb'))
        metadata(os.fstat(guard.fileno()))
        fcntl.flock(guard, fcntl.LOCK_EX | fcntl.LOCK_NB)
        native = stack.enter_context(directory(BASE))
        fcntl.flock(native, fcntl.LOCK_EX | fcntl.LOCK_NB)
        specs = {}
        if generation in NEW_MANIFESTS:
            plan_path,pins,specs = recent(generation)
        else:
            pins = roster() if generation == 1 else roster_v2()
            plan_path = PLAN if generation == 1 else PLAN_V2
        need(only is None or only in pins, 'unreviewed build')
        raw = None if action == 'plan' else committed(plan_path,checksum)
        rows = {} if raw is None else parse(raw)['trials']
        need(raw is None or set(rows) == set(pins), 'trial roster changed')
        base = None
        if generation != 4:
            _, base = retry.read_base(committed(BASE_ARCHIVE, retry.V4))
        names = [only] if only else sorted(pins)
        fds = {n:stack.enter_context(directory(BASE / n)) for n in names}
        stats = [os.fstat(fd) for fd in [native, *fds.values()]]
        need(len({s.st_ino for s in stats}) == len(stats) and len({s.st_dev for s in stats}) == 1,
             'aliased builds or different filesystems')
        work, probes, repairs = {}, {}, []
        space = os.fstatvfs(native)
        block = space.f_frsize
        blocks = files = 0
        for name, fd in fds.items():
            # All selected builds must pass before the first update.
            row, tree, selected, pending = inspect(name, fd, base, pins[name], action, specs.get(name), rows.get(name))
            rows[name] = row
            work[name] = pending_summary(selected, pending)
            if action == 'restore' and os.fstat(fd).st_mtime_ns != tree[''].mtime:
                repairs.append(name)
            for leaf in pending:
                _, mode, stamp, size = selected[leaf]
                probes.setdefault(mode, stamp)
                blocks += (size + block - 1) // block
                files += 1
            del tree, selected, pending
        source = (dict(manifests=list(MANIFESTS)) if generation == 1 else
                  dict(archive_set_sha256=V2_ARCHIVES, publication_set_sha256=V2_RECORDS))
        if generation in NEW_MANIFESTS:
            source = dict(manifest_sha256=NEW_MANIFESTS[generation])
        plan = dict(schema=generation, base=retry.V4 if generation != 4 else None,
                    archives=pins, trials=rows, **source, **FLAGS)
        if action == 'plan':
            return plan
        need(encode(plan) + b'\n' == raw, 'plan differs from verified trials')
        if apply:
            for name, fd in fds.items():
                attached(name, fd)
            if files and action == 'restore':
                need(blocks < space.f_bavail and files < space.f_favail, 'insufficient recovery space')
            if action == 'retire':
                for mode, stamp in probes.items():
                    roundtrip(native, mode, stamp)
            for name, fd in fds.items():
                if not work[name][0] and name not in repairs:
                    continue
                # Keep peak memory bounded to one trial and the shared base.
                row, tree, selected, pending = inspect(name, fd, base, pins[name], action, specs.get(name), rows.get(name))
                need(row == rows[name] and pending_summary(selected, pending) == work[name],
                     'changed before update')
                change(name, fd, native, tree, selected, pending, action == 'retire')
                del tree, selected, pending
        return dict(action=action, applied=apply, plan_sha256=checksum, only=only,
                    root_mtime_repairs=repairs,
                    changes={name:w[0] for name,w in work.items()},
                    bytes=sum(w[1] for w in work.values()), **FLAGS)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('plan', 'retire', 'restore'))
    parser.add_argument('--generation', type=int, choices=(1, 2, 3, 4), default=1)
    parser.add_argument('--sha256')
    parser.add_argument('--only')
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    report = execute(args.action, args.sha256, args.apply, args.only, generation=args.generation)
    sys.stdout.buffer.write(encode(report) + b'\n')
