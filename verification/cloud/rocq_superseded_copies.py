"""Recover identical compile-only copies from one completed Rocq kernel audit.

Use only while all proof and build directories are idle. No compiler output
or command input is retired. The checkout, original indexes and the entire
kernel audit remain untouched. Rehydrate old direct origins before reusing
them or checking historical paths. Use the same --batch for every operation
on a given index (initial, copy or trace). Example from the repository root:

    python3 -B verification/cloud/rocq_superseded_copies.py plan > verification/cloud/evidence/rocq-superseded-copies-v1/index.json
    # Commit the index, then use its SHA-256 for every operation.
    python3 -B verification/cloud/rocq_superseded_copies.py retire --sha256 DIGEST
    python3 -B verification/cloud/rocq_superseded_copies.py retire --sha256 DIGEST --apply
    python3 -B verification/cloud/rocq_superseded_copies.py restore --sha256 DIGEST --only agua-pending-worker-v2 --apply
"""
import argparse
from contextlib import ExitStack
import fcntl
import os
from pathlib import Path
import sys

from linux_job import DEFAULT_LOCK
import rocq_diagnostic_archive as retry
from rocq_diagnostic_archive import digest, directory, encode, need, parse
from rocq_refused_copies import BASE, EVIDENCE, FLAGS, committed, read_member, restore_one
from rocq_startup_copies import check_rows, history_times, matches, metadata, single_file

AUDIT = 'agua-worker-reader-audit-v1'
INDEX = EVIDENCE / 'rocq-superseded-copies-v1/index.json'
BASE_ARCHIVE = EVIDENCE / 'agua-pending-erec-suffix-v4/build.tar.gz'
AUDIT_PINS = {
    'kernel-receipt.json': '3beee895027549f45a9516107bc9bb87ed9a6d9e187856086c1d60d870db1dab',
    'driver-exit.json': '61a822d742bc8d825ace0ecbd7798d6aceff93ca10748b7ee1fca5ed81ee7368',
    'inspect-finish.log': '2ca94d1b354e581701453d082bacf0a64b437cb27472712d3708102b857c8f62',
}
# Each archive embeds its original plan, successful markers and receipts.
# Deliberately omit the latest diagnostic, any audit, and the current origins.
PINS = {
    'agua-elf-linked-queue-v3': 'd32584ee044b256fd9b315137c23c8904be30e6caf07df6f1d17f8dc684d3b57',
    'agua-guards-and-map-v4': '77bb683b019587c4e6d048c5fb386f0948ed791ee079dbe5e95bb04012cd21f5',
    'agua-live-rows-v5': '02ba9267ca406bf44df80d6f35cfe76ad1cd2ffcd3dff7a7873997dcfca4a9d8',
    'agua-loaded-startup-v12': 'dccbf2f617b4a10a387e748e633ad9ae8ac8f6f4858b032882c3057d47881be5',
    'agua-open-combined-v2': '90d5d0e53cb520903f457e78d197743d64eb0fd1446fd744472dd9fa135492cc',
    'agua-open-startup-all-v1': '24809f2ae6ae45c50ba47bb0a84f47b086d0ed7056c0931bb4faf8dc1c88e5c4',
    'agua-ordered-workers-v3': 'f85e149d8f77132974489e810a3549dbae1ac16f7b8fcdd276bb61473eb5cd0d',
    'agua-pending-block-check-v2': 'b5b454a07799f67ac9ac5f296ac177ca0674924dfb4931358a8687fc08a2dce2',
    'agua-pending-block-stores-v1': '476237b5626776bc823826efe3289a38129174a2977acadc22036e61594dbfb7',
    'agua-pending-ind-residual-v1': 'c5380e3fae254a448637d830388190abf2d80e5ee87f1fb3533b0f03ccdedcc2',
    'agua-pending-rich-queue-v2': '204bf09504e22c07436b80460e06dbe9f534ab10272ec7e5824343f28cddd654',
    'agua-pending-value-calls-v2': 'cb330519746c009abcbf70e100ff024b24575ccc1c9d426429864fcc7a958769',
    'agua-pending-worker-v2': 'b8870378b9195c66e4e7bf33f6bd05da6d52da48c855e86a947299464538e3f1',
    'agua-pin-calls-v4': '37d858e5a7be7cfafbe8a48e6dc69cb69a7ad99f0fbba3c58df60c43199dfda8',
    'agua-worker-core-local-v4': 'd519d9d64b9b4b77a197f5eb4aa9796b66c91006a9021ed47d900a7e135788bc',
}


# Once the worker and reader advanced, these six compiler selections were
# superseded. Keep both latest origins live and the older recovery index stable.
COPY_INDEX = EVIDENCE / 'rocq-superseded-copies-v2/index.json'
COPY_PINS = {
    'agua-worker-copy-loop-v3': '498e3c590e0c0b56e3799b87046bc7abb3eb0fdcdb4a1f4c42d0b13671e5c998',
    'agua-worker-reader-joined-v1': '258d579b4fa90254d9fbf71b2bead8bdcc55bad094fb1c272f7537a0ec35da8e',
    'x64-rom-copy-loop-v4': '25695ebf7bb79698056b74ecb091b5ffff951b248b6a8108e5b5535eb0961bba',
    'x64-rom-copy-loop-v8': 'd8ad49e101b37ccad7f3af722580f3c945d66ef0a6dabc2454db8f3b8b9b9a6a',
    'x64-rom-copy-prep-v3': '43e205c052281a42c408c6965fc66baded4ad2555d41d796ee3df8bb3b731a42',
    'x64-rom-reader-v4': '6b80d55b0bf29ad56b4f1463538281b72adb5fe7aae16983a8a3e227f15a9af7',
}


# Five full tar archives and two compact retry archives. Full archives
# retain the live nanosecond timestamps in the index, as in main-closed.
# Do not add the active origins or parents of other recovery indexes.
TRACE_INDEX = EVIDENCE / 'rocq-superseded-copies-v3/index.json'
TRACE_TAR = {
    'agua-elf-main-return-v5': '98fadf3857cd81347d9bfe40f562a92d8fb5677d43c1cdafedecfe67ac29aa22',
    'agua-elf-return-trace-v1': '2400d202d206afed9de454b752e2260730fa3edfa3b057da30129246b58fc28a',
    'agua-pending-source-match-v2': '0e269c072449f0f02059c5339f277ea38c71e10f29d73d5612a0811bbe7d7436',
    'agua-pending-verdict-v9': '1abf6f626d32a6fe7c005cd2a3ccb2ed577da05db8eebbed1334e0ef05b7c34e',
    'agua-source-pending-v4': 'c64d6f798ed4afb60949350749dd2f883668ec1dc335d2ec54c487aabf741ae5',
}
TRACE_RETRY = {
    'agua-pending-erec-suffix-v9': '310c9be6d2b228c88161d61b33100be3a40953ce9b97082fb35395e367473c77',
    'x64-main-read-local-v3': 'f7663816bd177ac6c6ac2718d285754db24b94513f1bd0c0037d076f7fc499bd',
}


def recovery_source(fd):
    """Read the pinned, completed audit's exact source and object input set."""
    published = {k: committed(EVIDENCE / AUDIT / k, v) for k, v in AUDIT_PINS.items()}
    root = BASE / AUDIT
    wait = parse(published['driver-exit.json'])
    raw = single_file(fd, 'result.json')
    result = parse(raw)
    need(wait['exit_code'] == wait['wait_status'] == 0 and wait['signal'] is None
         and wait['result_sha256'] == digest(raw)
         and result['status'] == 'recursive_kernel_checked_not_correspondence_accepted'
         and result['recursive_kernel_checked'] is True and not result['compile_only']
         and len(result['assumption_categories']) == 4
         and set(result['assumption_categories'].values()) == {'empty'}, 'wrong audit result')
    terminal = result['kernel_receipt']
    path = Path(terminal['receipt'])
    need(terminal == result['commands'][-1] and path.name == 'receipt.json'
         and path.parent.parent == root / 'evidence'
         and terminal['receipt_sha256'] == AUDIT_PINS['kernel-receipt.json'], 'wrong kernel reference')
    with directory(path.parent) as attempt:
        receipt = single_file(attempt, path.name)
    need(receipt == published['kernel-receipt.json'], 'kernel receipt differs')
    rc = parse(receipt)
    need(rc['status'] == 'command_passed_not_proof_accepted' and rc['exit_code'] == 0
         and rc['failure'] is None and Path(rc['command'][0]).name == 'coqchk' and rc['cwd'] == str(root)
         and all(doc[k] is False for doc in [wait, result, rc] for k in FLAGS), 'kernel status')
    inputs = rc['inputs']
    objects = {Path(p).name: key for p, key in inputs.items() if p.endswith('.vo')}
    need(len(objects) == 7117 and len(inputs) == 14242, 'different audited closure')
    return {leaf: (inputs[str(root / leaf)], inputs[str(root / leaf[:-1])]) for leaf in objects}


def select(name, tree, audited):
    """Select only redundant successful reuses. Protect every command's inputs and outputs."""
    result = parse(tree['result.json'].data)
    need((name in PINS or name in COPY_PINS or name in TRACE_TAR or name in TRACE_RETRY)
         and result['status'] == 'compiled_diagnostic_not_kernel_checked'
         and result['compile_only'] is True and result['recursive_kernel_checked'] is False
         and not result['failed_modules'] and not result['blocked_modules'], 'not a selected diagnostic')
    build = BASE / name
    protected = set()
    for ref in result['commands']:
        path = str(Path(ref['receipt']).relative_to(build))
        rc = parse(tree[path].data)
        for file in (*rc['inputs'], *rc['expected_outputs']):
            if file.endswith('.vo'):
                need(Path(file).parent == build, 'external object input or output')
                protected.add(Path(file).name)
    rows = {}
    for module in result['reused_modules']:
        leaf = module + '.vo'
        marker = parse(tree['compiled/' + module + '.json'].data)
        need(marker['kind'] == 'reused_successful_linux_compile' and marker['module'] == module
             and module not in result['compiled_modules'], 'unexpected compiler output')
        key = marker['object_sha256']
        if leaf not in protected and audited.get(leaf) == (key, marker['source_sha256']):
            rows[leaf] = key
    need(rows, 'no exact duplicates')
    return rows


def compare(fd, anchor, leaf, key, saved=None):
    payload = read_member(anchor, leaf)[0]
    need(digest(payload) == key, 'audit object differs: ' + leaf)
    try:
        data, attrs, sig = read_member(fd, leaf)
    except FileNotFoundError:
        need(saved is not None, 'missing working file: ' + leaf)
        attrs, sig = saved[1:], None
    else:
        need(data == payload, 'different object bytes: ' + leaf)
    row = [key, *attrs]
    need(len(payload) == attrs[-1] and (saved is None or saved == row), 'different metadata: ' + leaf)
    return payload, row, sig


def prepare(name, fd, base, anchor, audited, action, saved, pins, times, *, post=False):
    if name in TRACE_TAR:
        root, tree = retry.read_base(committed(EVIDENCE / name / 'build.tar.gz', pins[name]))
    else:
        root, tree = retry.decode(base, retry.V4, committed(EVIDENCE / name / 'build.retry.xz', pins[name]))
    need(root == name, 'wrong build')
    actual, objects = retry.scan_fd(fd, objects=True)
    # Only restore may repair a changed directory time. Its final check
    # must see the exact saved root timestamp after the repair.
    phase = 'check' if post else action
    if name in TRACE_TAR:
        bound = None if saved is None else times[name]
        times[name] = history_times(tree, actual, phase, bound)
        stamp = times[name]['root_ns']
    else:
        matches(tree, actual, phase)
        stamp = tree[''].mtime
    # Each original .vo named by a command must still be present. For
    # prior retirements substitute only the verified recovery digests.
    retry.validate(name, tree)
    candidates = select(name, tree, audited)
    retry.validate(name, actual, {**candidates, **objects} if saved is not None else objects)
    if saved is not None:
        check_rows(saved, candidates)
    rows, pending = {}, []
    for leaf, key in sorted(candidates.items()):
        _, rows[leaf], sig = compare(fd, anchor, leaf, key, None if saved is None else saved[leaf])
        need((sig is not None) == (leaf in objects), 'working inventory changed')
        if (action == 'retire' and sig is not None) or (action == 'restore' and sig is None):
            pending.append(leaf)
    return rows, pending, stamp


def change(name, fd, staging, anchor, rows, pending, stamp, retiring):
    if not pending and os.fstat(fd).st_mtime_ns == stamp:
        return
    try:
        for leaf in pending:
            payload, row, sig = compare(fd, anchor, leaf, rows[leaf][0], rows[leaf])
            with directory(BASE / name) as current:
                need(os.path.samestat(os.fstat(current), os.fstat(fd)), 'moved build')
            if retiring:
                need(sig == retry.snapshot(os.stat(leaf, dir_fd=fd, follow_symlinks=False)),
                     'object changed before retirement')
                os.unlink(leaf, dir_fd=fd)
            else:
                need(sig is None, 'refusing to overwrite working object')
                restore_one(staging, fd, leaf, row[1:], payload)
    finally:
        os.utime(fd, ns=(stamp, stamp))
        os.fsync(fd)
        if not retiring:
            os.fsync(staging)


def execute(action, checksum=None, apply=False, only=None, batch='initial'):
    groups = (PINS, COPY_PINS, TRACE_TAR, TRACE_RETRY)
    need(len(set().union(*groups)) == sum(map(len, groups)), 'overlapping archive groups')
    batches = {'initial': (PINS, INDEX), 'copy': (COPY_PINS, COPY_INDEX),
               'trace': ({**TRACE_TAR, **TRACE_RETRY}, TRACE_INDEX)}
    need(batch in batches, 'bad batch')
    pins, location = batches[batch]
    need(action in ('plan', 'retire', 'restore') and (action != 'plan' or not (checksum or apply or only))
         and (only is None or only in pins), 'bad action or build')
    with ExitStack() as stack:
        lock_dir = stack.enter_context(directory(DEFAULT_LOCK.parent))
        lock = stack.enter_context(os.fdopen(os.open(DEFAULT_LOCK.name, retry.READ, dir_fd=lock_dir), 'rb'))
        metadata(os.fstat(lock.fileno()))
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        native = stack.enter_context(directory(BASE))
        fcntl.flock(native, fcntl.LOCK_EX | fcntl.LOCK_NB)
        anchor = stack.enter_context(directory(BASE / AUDIT))
        audited = recovery_source(anchor)
        _, base = retry.read_base(committed(BASE_ARCHIVE, retry.V4))
        saved = None
        times = {}
        if action != 'plan':
            record = parse(committed(location, checksum))
            saved = record['copies']
            need(set(saved) == pins.keys(), 'wrong index roster')
            if batch == 'trace':
                times = record.get('times')
                need(type(times) is dict and times.keys() == TRACE_TAR.keys(),
                     'wrong historical time roster')
        copies = {} if saved is None else dict(saved)
        names = (only,) if only else tuple(pins)
        targets = {n: stack.enter_context(directory(BASE / n)) for n in names}
        staging = stack.enter_context(directory(BASE / 'recovery'))
        folders = [anchor, staging, *targets.values()]
        need(len({os.fstat(d).st_ino for d in folders}) == len(folders)
             and all(os.fstat(d).st_dev == os.fstat(staging).st_dev for d in folders),
             'aliased directories or different filesystems')
        work = {}
        for name, fd in targets.items():
            copies[name], pending, stamp = prepare(name, fd, base, anchor, audited, action,
                                                   None if saved is None else saved[name], pins, times)
            work[name] = pending, stamp
        index = dict(schema=1, audit=AUDIT, bindings=AUDIT_PINS, archives=pins, base=retry.V4,
                     copies=copies, **FLAGS)
        if batch == 'trace':
            index['times'] = times
        if action == 'plan':
            return index
        need(digest(encode(index) + b'\n') == checksum, 'different recovery index')
        if apply:
            for name, (pending, stamp) in work.items():
                change(name, targets[name], staging, anchor, copies[name], pending, stamp, action == 'retire')
                _, remain, _ = prepare(name, targets[name], base, anchor, audited, action,
                                       copies[name], pins, times, post=True)
                need(not remain, 'incomplete update: ' + name)
        return dict(action=action, applied=apply, sha256=checksum, audit=AUDIT,
                    changes={n: len(rows) for n, (rows, _) in work.items()},
                    bytes=sum(copies[n][k][-1] for n, (rows, _) in work.items() for k in rows), **FLAGS)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('plan', 'retire', 'restore'))
    parser.add_argument('--sha256')
    parser.add_argument('--batch', choices=('initial', 'copy', 'trace'), default='initial')
    parser.add_argument('--only', choices=sorted(set().union(PINS, COPY_PINS, TRACE_TAR, TRACE_RETRY)))
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    sys.stdout.buffer.write(encode(execute(args.action, args.sha256, args.apply, args.only, args.batch)) + b'\n')
