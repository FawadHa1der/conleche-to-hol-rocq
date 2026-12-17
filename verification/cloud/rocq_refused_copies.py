"""Recoverable .vo storage for the refused Main and Agua audits on Linux.

Only operate on idle proof trees. The successful builds, compiler
origins, all command evidence and all Git archives are read-only here.
No kernel read these files. The supervisor hashed them before admission.
Keep each refused audit out of later origin lists until restored.
For Main, add --main-attempt 2 or 3 to every command and use
verification/cloud/evidence/main-stop-acquired-copies-v1/index-v2.json
or index-v3.json respectively. Commit and pin each index independently.

python3 -B verification/cloud/rocq_refused_copies.py plan > verification/cloud/evidence/agua-effects-working-copies-v1/index.json
# Commit the index and record its SHA-256 before applying either operation.
python3 -B verification/cloud/rocq_refused_copies.py retire --sha256 DIGEST
python3 -B verification/cloud/rocq_refused_copies.py retire --sha256 DIGEST --apply
python3 -B verification/cloud/rocq_refused_copies.py restore --sha256 DIGEST --apply
"""
import argparse
from contextlib import ExitStack
import ctypes
from dataclasses import dataclass
import fcntl
import os
from pathlib import Path
import re
import secrets
import stat
import sys

from hol_log_cold import git_bytes
from linux_job import DEFAULT_LOCK
import rocq_diagnostic_archive as archive
from rocq_diagnostic_archive import component, directory, digest, encode, need, parse
from rocq_startup_copies import history_times, metadata, single_file


REPO = Path('/workspace/conleche-to-hol-rocq')
BASE = Path('/workspace/.proof-native')
EVIDENCE = Path('verification/cloud/evidence')
INDEX = EVIDENCE / 'agua-effects-working-copies-v1/index.json'
OLD = 'agua-effects-audit-v1'
OK = 'agua-effects-audit-v2'
ORIGINS = {'agua-rows-audit-v1': 6868, 'agua-ordered-effects-v8': 164}
PINS = {
    OLD: {
        'build.tar.gz': '28e4ef910b5abe1b5683848cac5645cc562c3e41f31e308d512332f361d7ecb6',
        'launch-tool-return.json': 'a94661c5882c2797ed8994ac52a539396d0701a6d36fe48f381e85e48a104478',
        'driver.log': '326d634e151cc4e020b2ce41e546ff42a6fcd537dc17342c898eb90a5e05f2dc',
        'terminal-tool-return.json': 'ecd18c728c21e812a63ae92a77d080b2b77dbcd0e6287cd0c7e9bfb442b88624',
        'inspect-stop-v2.log': 'a7608a7947eb072d4f0dac67b57aaeb8e7bea4a8f1bd6df953a39cfa6510150f',
        'check-origins.log': 'c23001a5c33d0f89673736656eb4a42f4af42005f25100db6477aac29ce75446',
    },
    OK: {
        'build.tar.gz': '4cf14e5f8ca1c4bc93941bf6987e3ccdc72a6480120ebf56192b57e981ee11a9',
        'launch-tool-return.json': '0a8947df227014ad687479c283da916036c23596e6484cfb4df3a51a29f7ca82',
        'driver.log': 'a9f519b81cd19d60a5cf6d51bef57828048a8e4f3469d420fdee1eefb39bb273',
        'driver-exit.json': 'c20205e6d150b8ffb89afdbc831e70bc9f00046863cb21ed01d3740f0045b0eb',
        'inspect-finish.log': 'b813c825ac8942b0ffc3e8532b01faa93b4ad6558094ae1ebbb243043a3b6557',
        'check-origins.log': '104e184b18f2f8b6a63276e98a93f2273ccd8119322b941ab014551f04fe5aff',
        'kernel-receipt.json': 'da5ec664f7133934405b4123bfbe30de85ff7e61b7f15190ba523ad1189c5e41',
    },
}
MAIN_PINS = {
    'main-stop-acquired-v2': {
        'build.tar.gz': 'f94acbfe3bf52566126a88aa5921cdafdd8e64e410186e386d9aaa110c3d478a',
        'driver.log': '7f62ad78f64f5d905f94b7b366ef681db6b120d7aec999da8baa83e5a58c45dd',
        'launch-tool-return.json': '3accced266d370197f152af1781a90fc308ecd7ada27e8d17bc59025a5c7edde',
        'terminal-tool-return.json': '2ec97f37514e3328bcfb5ab8a13d635f986ecdf5957f95fcbbd96b0969132745',
    },
    'main-stop-acquired-v3': {
        'build.tar.gz': '54ca94fad3f58dcd517fa2f8ea4caf83d8123e4d41cac98b4a6d773853c9ea2c',
        'driver.log': 'fc1737020b78b972f8f3e62ce6390b5245a798cf4615ddf61861cd1af767c8dd',
        'launch-tool-return.json': '8925c1386e8c1ffb39f087d90f0035b4a6b72ae452903433a8447d08e78c987b',
        'terminal-tool-return.json': '9d4e6d94cdb5f192be162425b7f9ff3acdbdcfd0e81252d6a6ae75204fe199c9',
    },
    'main-stop-acquired-v4': {
        'build.tar.gz': '58e445e4306a466c306349caead903709054882f66d3d21abd4372041452de23',
        'driver.log': '3b0abf4d0d9da5980703f21eb800df0c0aadeaa2936410583775995c95a2aacd',
        'launch-tool-return.json': '721d10903e8f349623296a5c267a74be5d041cc8e510d19fa57404d3e5971f9b',
        'terminal-tool-return.json': 'addb3a2e8d27a68cfe9e403e05e17031de3827e60424b464bd56369186c6f520',
        'kernel-receipt.json': 'ed48069d07486bac7d86b3f8bfbde0519d73d018e007f6ca82acda6b25162576',
    },
}
MAIN_PARENT = 'main-stop-acquired-v1'
MAIN_IDENTITY = 'e6bddf5db889327d2ab3d63f2834212bd614258791ad7ca8d7d945772c218dc8'
FLAGS = dict(proof_acceptance=False, full_port_complete=False)


@dataclass(frozen=True)
class Case:
    old: str
    checked: str
    origins: dict
    pins: dict
    index: Path
    profile: str


def selection(attempt):
    if attempt is None:
        return Case(OLD, OK, ORIGINS, PINS, INDEX, 'agua-effects')
    need(type(attempt) is int and attempt in (2, 3), 'invalid Main attempt')
    old = f'main-stop-acquired-v{attempt}'
    checked = 'main-stop-acquired-v4'
    return Case(old, checked, {MAIN_PARENT: 1743}, {k: MAIN_PINS[k] for k in (old, checked)},
                EVIDENCE / f'main-stop-acquired-copies-v1/index-v{attempt}.json', 'main')


def committed(path, checksum):
    with directory((REPO / path).parent) as parent:
        raw = single_file(parent, path.name)
    need(digest(raw) == checksum, 'changed publication: ' + str(path))
    git_bytes(REPO, path, checksum)
    return raw


def verify_run(case, name, tree, records):
    """Bind both historical checks to their reviewed command evidence."""
    build = BASE / name
    result = parse(tree['result.json'].data)
    identity = parse(tree['identity.json'].data)
    session = parse(records['launch-tool-return.json'])['result']['session_id']
    total = sum(case.origins.values())
    # Main predates --keep-going and its per-module failure maps.
    if case.profile == 'main':
        need('blocked_modules' not in result and 'failed_modules' not in result, 'unexpected legacy status')
    else:
        need(not result['blocked_modules'] and not result['failed_modules'], 'incomplete reuse')
    modules = result['reused_modules']
    need(len(set(modules)) == len(modules) == total and not result['compiled_modules']
         and result['compile_only'] is result['partial_certificate_issued'] is False
         and identity['profile'] == case.profile
         and [row['path'] for row in identity['origins']] == [str(BASE / parent) for parent in case.origins]
         and len(result['commands']) == 6, 'not the reviewed reuse-only audit')
    for j, ref in enumerate(result['commands']):
        path = Path(ref['receipt'])
        need(path.parent.parent == build / 'evidence' and path.name == 'receipt.json', 'receipt path')
        raw = tree[str(path.relative_to(build))].data
        need(digest(raw) == ref['receipt_sha256'], 'receipt changed')
        receipt = parse(raw)
        need(receipt['cwd'] == str(build) and all(receipt[k] is False for k in FLAGS), 'wrong receipt')
        for leaf, sha in receipt['evidence_files'].items():
            need(digest(tree[str(path.parent.relative_to(build) / component(leaf))].data) == sha,
                 'command evidence changed')
        if j < 5:
            need(receipt['status'] == 'command_passed_not_proof_accepted' and receipt['exit_code'] == 0
                 and not any(p.endswith('.vo') for p in receipt['inputs']), 'preflight receipt')
    need(all(doc[k] is False for doc in (result, identity) for k in FLAGS)
         and Path(receipt['command'][0]).name == 'coqchk' and not receipt['expected_outputs'],
         'audit flags or kernel command')
    if case.profile == 'main':
        need(identity['origins'][0]['identity_sha256'] == MAIN_IDENTITY, 'different Main origin')
        need({k for k in receipt['inputs'] if k.endswith('.vo')} ==
             {str(build / (n + '.vo')) for n in modules}, 'different Main object inputs')
        if name == case.old:
            attempt = path.parent.relative_to(build)
            need({k for k in tree if Path(k).parent == attempt} ==
                 {str(attempt / k) for k in ('request.json', 'admission.json', 'receipt.json')},
                 'unexpected kernel files')
            admission = parse(tree[str(attempt / 'admission.json')].data)
            need(admission['effective_headroom_bytes'] < 23 * 2**30
                 and receipt['policy']['reserve_bytes'] == 7 * 2**30
                 and receipt['policy']['rss_cap_bytes'] == 16 * 2**30, 'different Main admission')
    if name == case.old:
        terminal = parse(records['terminal-tool-return.json'])
        need(terminal['arguments']['session_id'] == session and terminal['result']['exit_code'] == 1
             and result['status'] == 'failed' and result['recursive_kernel_checked'] is False
             and receipt['status'] == 'admission_refused' and receipt['exit_code'] is None
             and 'leader' not in receipt and set(receipt['evidence_files']) == {'request.json', 'admission.json'}
             and receipt['failure'] == 'RuntimeError: insufficient measured headroom for cap plus reserve',
             'not the admission refusal')
    else:
        if case.profile == 'main':
            terminal = parse(records['terminal-tool-return.json'])
            need(terminal['arguments']['session_id'] == session and terminal['result']['exit_code'] == 0,
                 'Main retry did not exit successfully')
        else:
            exit_record = parse(records['driver-exit.json'])
            need(exit_record['session'] == session and exit_record['observed_wait_code'] == 0
                 and exit_record['launch_sha256'] == digest(records['launch-tool-return.json'])
                 and exit_record['result_sha256'] == digest(tree['result.json'].data)
                 and exit_record['receipt_sha256'] == digest(raw), 'driver exit differs')
        need(raw == records['kernel-receipt.json']
             and result['status'] == 'recursive_kernel_checked_not_correspondence_accepted'
             and result['recursive_kernel_checked'] is True and result['kernel_receipt'] == ref
             and receipt['status'] == 'command_passed_not_proof_accepted' and receipt['exit_code'] == 0
             and len(result['assumption_categories']) == 4 and set(result['assumption_categories'].values()) == {'empty'},
             'missing successful independent retry')
    lineage = result['origin_metadata_and_artifact_hashes']
    rows = {}
    counts = dict.fromkeys(case.origins, 0)
    for module in modules:
        need(re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', module), 'invalid module')
        leaf = module + '.vo'
        relative = 'compiled/' + module + '.json'
        marker = parse(tree[relative].data)
        parent = marker['origin_marker']
        original = marker['original_compile_receipt']
        origin = Path(parent['path']).parents[1].name
        key = marker['object_sha256']
        need(origin in case.origins and marker['module'] == module
             and marker['kind'] == 'reused_successful_linux_compile'
             and parent['path'] == str(BASE / origin / relative)
             and lineage[parent['path']] == parent['sha256']
             and lineage[original['receipt']] == original['receipt_sha256']
             and not Path(original['receipt']).is_relative_to(BASE / case.old)
             and receipt['inputs'][str(build / leaf)] == lineage[str(BASE / origin / leaf)] == key,
             'unexpected lineage for ' + module)
        rows[leaf] = (key, origin, digest(tree[relative].data))
        counts[origin] += 1
    need(counts == case.origins, 'origin counts')
    return rows


def reviewed(case, name, fd, action, saved):
    records = {key: committed(EVIDENCE / name / key, pin) for key, pin in case.pins[name].items()}
    root, tree = archive.read_base(records.pop('build.tar.gz'))
    need(root == name, 'archive root')
    actual, _ = archive.scan_fd(fd)
    times = history_times(tree, actual, action, saved)
    return verify_run(case, name, tree, records), times


def read_member(fd, leaf):
    """Reject aliases, non-regular files and metadata a byte copy cannot restore."""
    with os.fdopen(os.open(component(leaf), archive.READ | os.O_NOATIME, dir_fd=fd), 'rb') as stream:
        st = os.fstat(stream.fileno())
        attrs = metadata(st)
        need(st.st_size <= archive.MAX_FILE and st.st_uid == os.geteuid()
             and st.st_gid == os.getegid() and not os.listxattr(stream.fileno()), 'unsafe metadata')
        data = stream.read(st.st_size + 1)
        signature = archive.snapshot(st)
        need(signature == archive.snapshot(os.fstat(stream.fileno())) and len(data) == st.st_size,
             'object changed while reading')
    return data, attrs, signature


def object_pair(case, dirs, leaf, spec, saved=None):
    key, origin, _ = spec
    payload, _, _ = read_member(dirs[case.checked], leaf)
    need(digest(payload) == key and read_member(dirs[origin], leaf)[0] == payload,
         'recovery copies differ: ' + leaf)
    try:
        data, attrs, sig = read_member(dirs[case.old], leaf)
    except FileNotFoundError:
        need(saved is not None, 'missing original working copy: ' + leaf)
        attrs, sig = saved[2:], None
    else:
        need(data == payload, 'changed original: ' + leaf)
    row = [key, origin, *attrs]
    need(len(attrs) == 3 and all(type(n) is int for n in attrs)
         and 0 <= attrs[0] <= 0o777 and 0 <= attrs[1] < 2**63 and attrs[2] == len(payload)
         and (saved is None or row == saved), 'different copy metadata: ' + leaf)
    return payload, row, sig


def restore_one(staging, target, leaf, attrs, payload):
    """Publish through an independent inode, never overwrite a racing writer."""
    temp = '.restore-' + secrets.token_hex(16)
    fd = os.open(temp, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600, dir_fd=staging)
    try:
        with os.fdopen(fd, 'wb') as stream:
            stream.write(payload)
            stream.flush()
            os.fchmod(fd, attrs[0])
            os.utime(fd, ns=(attrs[1], attrs[1]))
            os.fsync(fd)
        need(read_member(staging, temp)[:2] == (payload, attrs), 'restore readback failed')
        rename = ctypes.CDLL(None, use_errno=True).renameat2
        rename.argtypes = (ctypes.c_int, ctypes.c_char_p, ctypes.c_int, ctypes.c_char_p, ctypes.c_uint)
        if rename(staging, os.fsencode(temp), target, os.fsencode(component(leaf)), 1):
            err = ctypes.get_errno()
            raise OSError(err, os.strerror(err))
    finally:
        try:
            os.unlink(temp, dir_fd=staging)
        except FileNotFoundError:
            pass


def change(case, staging, dirs, specs, rows, pending, retiring, stamp):
    target = dirs[case.old]
    try:
        for leaf in pending:
            data, row, sig = object_pair(case, dirs, leaf, specs[leaf], rows[leaf])
            with directory(BASE / case.old) as current:
                need(os.path.samestat(os.fstat(current), os.fstat(target)), 'working tree replaced')
            if retiring:
                need(sig == archive.snapshot(os.stat(leaf, dir_fd=target, follow_symlinks=False)),
                     'changed before retirement')
                os.unlink(leaf, dir_fd=target)
            else:
                need(sig is None, 'refusing to overwrite ' + leaf)
                restore_one(staging, target, leaf, row[2:], data)
    finally:
        os.utime(target, ns=(stamp, stamp))
        os.fsync(target)


def execute(action, checksum=None, apply=False, main_attempt=None):
    case = selection(main_attempt)
    need(action in ('plan', 'retire', 'restore') and (action != 'plan' or not (checksum or apply)), 'bad action')
    with ExitStack() as stack:
        lock_parent = stack.enter_context(directory(DEFAULT_LOCK.parent))
        lock = stack.enter_context(os.fdopen(os.open(DEFAULT_LOCK.name, archive.READ, dir_fd=lock_parent), 'rb'))
        metadata(os.fstat(lock.fileno()))
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        native = stack.enter_context(directory(BASE))
        fcntl.flock(native, fcntl.LOCK_EX | fcntl.LOCK_NB)
        dirs = {n: stack.enter_context(directory(BASE / n)) for n in (case.old, case.checked, *case.origins)}
        need(len({(os.fstat(fd).st_dev, os.fstat(fd).st_ino) for fd in dirs.values()}) == len(dirs),
             'aliased directories')
        if case.profile == 'main':
            parent = dirs[MAIN_PARENT]
            need(digest(single_file(parent, 'identity.json')) == MAIN_IDENTITY, 'different live Main origin')
        raw = committed(case.index, checksum) if action != 'plan' else None
        saved = parse(raw) if raw is not None else None
        specs, times = reviewed(case, case.old, dirs[case.old], action, saved['times'] if saved is not None else None)
        retry, checked = reviewed(case, case.checked, dirs[case.checked], 'check', saved['checked'] if saved is not None else None)
        need(specs == retry, 'different compiler markers or objects')
        live = {n for n in os.listdir(dirs[case.old]) if n.endswith('.vo')}
        retained = {n for n in os.listdir(dirs[case.checked]) if n.endswith('.vo')}
        need(live <= specs.keys() == retained, 'unexpected object set')
        rows = {}
        for leaf in sorted(specs):
            _, row, sig = object_pair(case, dirs, leaf, specs[leaf], saved['copies'][leaf] if saved is not None else None)
            need((sig is not None) == (leaf in live), 'object set changed')
            rows[leaf] = row
        index = dict(schema=1, source=case.old, checked_source=case.checked, times=times, checked=checked,
                     copies=rows, pins=case.pins, **FLAGS)
        if action == 'plan':
            return index
        need(encode(index) + b'\n' == raw, 'wrong committed index')
        retiring = action == 'retire'
        pending = sorted(live if retiring else specs.keys() - live)
        if apply:
            staging = stack.enter_context(directory(BASE / 'recovery'))
            need(os.fstat(staging).st_dev == os.fstat(dirs[case.old]).st_dev, 'restore requires one filesystem')
            change(case, staging, dirs, specs, rows, pending, retiring, times['root_ns'])
            expected = set() if retiring else set(specs)
            need({n for n in os.listdir(dirs[case.old]) if n.endswith('.vo')} == expected, 'unfinished operation')
            for leaf in specs:
                _, _, sig = object_pair(case, dirs, leaf, specs[leaf], rows[leaf])
                need((sig is not None) == (leaf in expected), 'post-check failed')
        return dict(action=action, applied=apply, index_sha256=checksum, verified=len(rows),
                    changes=len(pending), bytes=sum(rows[k][-1] for k in pending), **FLAGS)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('plan', 'retire', 'restore'))
    parser.add_argument('--sha256')
    parser.add_argument('--apply', action='store_true')
    parser.add_argument('--main-attempt', type=int, choices=(2, 3))
    args = parser.parse_args()
    sys.stdout.buffer.write(encode(execute(args.action, args.sha256, args.apply, args.main_attempt)) + b'\n')
