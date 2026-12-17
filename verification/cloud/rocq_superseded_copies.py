"""Recover identical compile-only copies from one completed Rocq kernel audit.

Use only while all proof and build directories are idle. No compiler output
or command input is retired. The checkout, original indexes and the entire
kernel audit remain untouched. Rehydrate old direct origins before reusing
them or checking historical paths. Use the same --batch for every operation
on a given index (initial, copy, trace, source or interrupted). Example from the repository root:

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
from restore_rocq_origins import RETRY_COQDEP, TIMED_STOPS
from rocq_staged_sources import PROTECTED, roundtrip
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


# Failed source diagnostics and the three separately reviewed operator stops.
# Neither group includes any kernel run, active origin or prior cache target.
SOURCE_INDEX = EVIDENCE / 'rocq-superseded-copies-v4/index.json'
STOP_INDEX = EVIDENCE / 'rocq-superseded-copies-v5/index.json'
SOURCE_TAR = {
    'agua-source-pending-v2': 'aa37ac339153d38ebd382f27733ecb6e15a13a1190f91e1d2969ca569d8eb737',
    'agua-source-pending-v3': '1ffe920b07457ab5e83a010857f06f6979175e46ce7c4a07d995818aa8097e03',
    'x64-main-call-v1': 'ecd2898262bffef0b5bc3eaffaeebe28c63313840d9d2796728746b98ec24163',
}
STOP_TAR = {
    'agua-pending-verdict-v6': 'c7cd5daedd1d45c73e34e9d6968b87cb4480fe6a2687b5292dbf074e9cf4161f',
    'agua-pending-verdict-v7': '303e2a4e87cb03a155d778363cc8587774ed7f8f403ee6142548b37ce61b8606',
    'agua-pending-verdict-v8': '5ce2db85eb432cfe98fbf92f625ad944f12922fea2f1f293e5009cce46264d6f',
}
REPORTS = ('launch-tool-return.json', 'terminal-tool-return.json', 'check-origins.log')
PUBLICATIONS = {
    'agua-source-pending-v2': (
        'cb294ec215d3377aa12bd0dc24db188355e8baa3cd3550e34324a4ba732f100f',
        '24f16a9e41aae8d33ddc47d6e785851a253caaedb854cec1445667ea48ee23ff',
        '4b0f83edca73f846d8f5fd9499370695e297f56a4bbb2ef7714ae9ef35eef48c',
    ),
    'agua-source-pending-v3': (
        '1e0a2b8547bdd8d38023bdc6f34e5e3ed72e9daab4fa719f0c0fa84ba584a842',
        '66614e6b586251199c905065c260e0b44f82894269999dbed960865fe7388daa',
        'ede7ca9d711158a28c8691b8e96f6d665a7850529a59cf5e5a854ea63f9c7ff4',
    ),
    'x64-main-call-v1': (
        '5e3d83b32e2426671660165d077dda41e5896a374b260d42a41cc531181a2cee',
        '9e2411e1b133f2ab967d524c6df3b80df3539278644f71270e2bd74d48fb3f0f',
        'aa0e41dfd0bb20528dbfcf109f08bd489786688781fd6808f0e13b4d935a1a31',
    ),
    'agua-pending-verdict-v6': (
        '38ca042c5d1de4718bd0aae95edfd49925b37f6df0889407854e56c10754ab0e',
        'efd0d3fb9aefb9bedcf6ce0fe2275038c95c926540269bae4e8160cdd2b9126d',
        '623262c03d954e0fb07fb635c4f1fa93f8e6ff24aacefa2df11f20861f30c87e',
    ),
    'agua-pending-verdict-v7': (
        'c0ed97e80d2b658d793c2fb119fc8f6f7fbccc44dce5e0e73de5c378a4897ad3',
        '7799f44fd2c857736612fd0dbf0ac4fef6e4b915441f36399a928fe54155b58d',
        '083f5ee12df030861eaf74957001e33682c0da79c53e16cbd45d940fb467017d',
    ),
    'agua-pending-verdict-v8': (
        'a89d245123770a78621341bd2dc91b2169d0eb8c8dde85db5c4aa92cac5bf781',
        '1480dfe4b5cc325a450e93143a922e2bcea877501411c2bb7854a5bd75b99af9',
        'cbb579c645e274077fd1c217b8e5cff6e6f3df5e4d5b5ad42754194e57414a98',
    ),
}


def publications(name, tree, stats):
    pins = PUBLICATIONS[name]
    launch, terminal, origins = (parse(committed(EVIDENCE/name/k, pin))
                                 for k,pin in zip(REPORTS, pins, strict=True))
    command = launch['arguments']['cmd'].split()
    need(launch['tool'] == 'exec_command' and '--compile-only' in command and '--keep-going' in command
         and command[command.index('--build')+1] == str(BASE/name)
         and terminal['tool'] == 'write_stdin' and terminal['result']['exit_code'] == 1
         and terminal['arguments']['session_id'] == launch['result']['session_id'], 'driver mismatch')
    verified = stats['new'] + stats['reused']
    need(digest(tree['coqdep.json'].data) == RETRY_COQDEP[name]
         and origins['proof_job_run'] is False and all(origins[k] is False for k in FLAGS)
         and origins['origins'] == [dict(origin=str(BASE/name), plan_modules=stats['modules'],
             copied_original_compiles=stats['reused'], verified_successful_compiles=verified,
             missing_success_markers=stats['modules']-verified)], 'different origin review')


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
    need(result['compile_only'] is True and result['recursive_kernel_checked'] is False,
         'not compile-only')
    if name in SOURCE_TAR or name in STOP_TAR:
        need(name not in PROTECTED and name != AUDIT and result['status'] == 'failed'
             and result['failed_modules'] and result['failure'], 'not a failed diagnostic')
    else:
        need((name in PINS or name in COPY_PINS or name in TRACE_TAR or name in TRACE_RETRY)
             and result['status'] == 'compiled_diagnostic_not_kernel_checked'
             and not result['failed_modules'] and not result['blocked_modules'], 'not a selected diagnostic')
    build = BASE / name
    protected = set()
    for ref in result['commands']:
        path = str(Path(ref['receipt']).relative_to(build))
        rc = parse(tree[path].data)
        for file in (*rc['inputs'], *rc['expected_outputs'], *rc.get('outputs', {})):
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
    if name in TRACE_TAR or name in SOURCE_TAR or name in STOP_TAR:
        root, tree = retry.read_base(committed(EVIDENCE / name / 'build.tar.gz', pins[name]))
    else:
        root, tree = retry.decode(base, retry.V4, committed(EVIDENCE / name / 'build.retry.xz', pins[name]))
    need(root == name, 'wrong build')
    actual, objects = retry.scan_fd(fd, objects=True)
    # Only restore may repair a changed directory time. Its final check
    # must see the exact saved root timestamp after the repair.
    phase = 'check' if post else action
    if name in TRACE_TAR or name in SOURCE_TAR or name in STOP_TAR:
        bound = None if saved is None else times[name]
        times[name] = history_times(tree, actual, phase, bound)
        stamp = times[name]['root_ns']
    else:
        matches(tree, actual, phase)
        stamp = tree[''].mtime
    # Each original .vo named by a command must still be present. For
    # prior retirements substitute only the verified recovery digests.
    validate = retry.validate
    if name in STOP_TAR:
        evidence = committed(EVIDENCE/name/'timed-stop.json', TIMED_STOPS[name])
        def validate(trial, entries, hashes=None):
            return retry.validate_interrupted(trial, entries, evidence, hashes)
    stats = validate(name, tree)
    if name in SOURCE_TAR or name in STOP_TAR:
        publications(name, tree, stats)
    candidates = select(name, tree, audited)
    validate(name, actual, {**candidates, **objects} if saved is not None else objects)
    if saved is not None:
        check_rows(saved, candidates)
    rows, pending = {}, []
    for leaf, key in sorted(candidates.items()):
        if name in SOURCE_TAR or name in STOP_TAR:
            need(digest(single_file(anchor, leaf[:-1])) == audited[leaf][1], 'audit source differs')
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
    groups = (PINS, COPY_PINS, TRACE_TAR, TRACE_RETRY, SOURCE_TAR, STOP_TAR)
    need(len(set().union(*groups)) == sum(map(len, groups)), 'overlapping archive groups')
    batches = {'initial': (PINS, INDEX), 'copy': (COPY_PINS, COPY_INDEX),
               'trace': ({**TRACE_TAR, **TRACE_RETRY}, TRACE_INDEX),
               'source': (SOURCE_TAR, SOURCE_INDEX), 'interrupted': (STOP_TAR, STOP_INDEX)}
    need(batch in batches, 'bad batch')
    pins, location = batches[batch]
    failure = batch in ('source', 'interrupted')
    history = pins if failure else TRACE_TAR
    if failure:
        need(set(STOP_TAR) == TIMED_STOPS.keys()
             and (set(SOURCE_TAR) | set(STOP_TAR)) == PUBLICATIONS.keys()
             and PROTECTED.isdisjoint(PUBLICATIONS) and AUDIT not in PUBLICATIONS,
             'wrong failure group')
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
        base = None
        if not failure:
            _, base = retry.read_base(committed(BASE_ARCHIVE, retry.V4))
        saved = None
        times = {}
        if action != 'plan':
            record = parse(committed(location, checksum))
            saved = record['copies']
            need(set(saved) == pins.keys(), 'wrong index roster')
            if batch == 'trace' or failure:
                times = record.get('times')
                need(type(times) is dict and times.keys() == history.keys(),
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
        index = dict(schema=1, audit=AUDIT, bindings=AUDIT_PINS, archives=pins, base=None if failure else retry.V4,
                     copies=copies, **FLAGS)
        if batch == 'trace' or failure:
            index['times'] = times
        if failure:
            index['publications'] = {n:PUBLICATIONS[n] for n in pins}
            index['dependency_indexes'] = {n:RETRY_COQDEP[n] for n in pins}
            if batch == 'interrupted':
                index['operator_stops'] = TIMED_STOPS
        if action == 'plan':
            return index
        need(digest(encode(index) + b'\n') == checksum, 'different recovery index')
        if apply:
            if failure:
                attrs = [copies[n][leaf] for n,(pending,_) in work.items() for leaf in pending]
                if action == 'retire':
                    for mode, stamp in {r[1]:r[2] for r in attrs}.items():
                        roundtrip(staging, mode, stamp)
                elif attrs:
                    fs = os.fstatvfs(staging)
                    need(sum((r[3]+fs.f_frsize-1)//fs.f_frsize for r in attrs) < fs.f_bavail
                         and len(attrs) < fs.f_favail, 'insufficient restore space')
            for name, (pending, stamp) in work.items():
                change(name, targets[name], staging, anchor, copies[name], pending, stamp, action == 'retire')
                _, remain, _ = prepare(name, targets[name], base, anchor, audited, action,
                                       copies[name], pins, times, post=True)
                need(not remain, 'incomplete update: ' + name)
            if failure:
                with directory(BASE / AUDIT) as live:
                    need(os.path.samestat(os.fstat(live), os.fstat(anchor))
                         and recovery_source(live) == audited, 'changed audit')
        return dict(action=action, applied=apply, sha256=checksum, audit=AUDIT,
                    changes={n: len(rows) for n, (rows, _) in work.items()},
                    bytes=sum(copies[n][k][-1] for n, (rows, _) in work.items() for k in rows), **FLAGS)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('plan', 'retire', 'restore'))
    parser.add_argument('--sha256')
    parser.add_argument('--batch', choices=('initial', 'copy', 'trace', 'source', 'interrupted'), default='initial')
    parser.add_argument('--only', choices=sorted(set().union(PINS, COPY_PINS, TRACE_TAR, TRACE_RETRY, SOURCE_TAR, STOP_TAR)))
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    sys.stdout.buffer.write(encode(execute(args.action, args.sha256, args.apply, args.only, args.batch)) + b'\n')
