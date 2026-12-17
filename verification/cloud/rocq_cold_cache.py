"""Keep one verified recovery blob per digest in each independent batch.

No build paths are opened. Run from the checkout while proof tools and all
other cache users are idle. Save the plan at PLAN and commit it before
retiring anything. Both updates are resumable and dry-run by default.

    python3 -B verification/cloud/rocq_cold_cache.py plan > verification/cloud/evidence/rocq-cold-cache-v1/plan.json
    python3 -B verification/cloud/rocq_cold_cache.py retire --sha256 DIGEST --apply
    python3 -B verification/cloud/rocq_cold_cache.py restore --sha256 DIGEST --only startup-copies-v1 --apply

Restore the desired store before using rocq_startup_copies.py on that store.
The default initial batch is unchanged. For the three later worker stores
use --batch worker on every operation and save the plan separately at
verification/cloud/evidence/rocq-cold-cache-v2/plan.json. The first owner
of a blob in sorted store order retains it. Omit --only for the whole
selected batch. No operation depends on another batch being hydrated.
"""
import argparse
from contextlib import ExitStack
import ctypes
import fcntl
import os
from pathlib import Path
import re
import secrets
import stat
import sys
import zlib

from hol_log_cold import git_bytes
from linux_job import DEFAULT_LOCK
from rocq_diagnostic_archive import MAX_FILE, READ, digest, directory, encode, need, parse, snapshot
from rocq_startup_copies import check_rows, metadata, single_file


REPO = Path('/workspace/conleche-to-hol-rocq')
NATIVE = Path('/workspace/.proof-native')
PLAN = Path('verification/cloud/evidence/rocq-cold-cache-v1/plan.json')
FLAGS = dict(proof_acceptance=False, full_port_complete=False)
PINS = {
    'branches-copies-v1': 'b9a244e1300372a4a68d91db0574d7a3805fd5365fa73be46ff98fd6e120b6d1',
    'history-copies-v1': '98f1254ae3ccfc00530e7d291d8af5232311fb39619dca31914d6a8895d0256b',
    'reviewed-11f927c023d606d29f554a9906f19612a4e12b095f6bf9fdf6b4f33e249857b5-copies-v1': '410ef5e3a4900151da5978e2c66e14baf61ba325189f4d3a06e7f565d00203e0',
    'reviewed-58da41778b4a87c7b67eac5f09a739714e6222ecde61105fb0c142d442847500-copies-v1': 'b05c257192c0387854a1c2cb6d1abbb8261348066f1c20dfde703dba286ea522',
    'reviewed-69405f48ab04d03b9d17a2bf59dc4d1a5df1cd89eda2c566c4a17afc7055b95e-copies-v1': 'bda45c46ddc48b26ada4686493eed6f60902b56fbbeb4dc6872b0b28a7ecca68',
    'reviewed-7dcd3d45cbc26cf9e31faebc5a3ea4f972b6d180015552c8c6023f87afb1bf87-copies-v1': '890ce448510a7ceb01bcf4bdf11038c365ce469ec271bfb4ef0008ccb4cae9a0',
    'reviewed-d80b490f2d98c0399c0acc4644e703a0b32ecaee778feac558749d245527cb76-copies-v1': '4d1869d9745655465d24978abcc24f571b6613ee29280205c0edd130e7d5ccba',
    'reviewed-e57281b463f0c9542b72ee6facd71b0745540f45d9c668161260f4ada1b4b1fb-copies-v1': 'da068a2d24b3f3336f589209d9f3a4f550116c8cff287e8394901c18d708a9b3',
    'startup-copies-v1': 'f418d98ebeeafe039f2153a6b59e0b1eb29014e394c4cde5cd97459eb37d6378',
}


# These indexes belong to agua-worker-copies-v5, v3 and v4, respectively.
# Their names and their compressed files do not depend on the older stores.
WORKER_PLAN = Path('verification/cloud/evidence/rocq-cold-cache-v2/plan.json')
WORKER_PINS = {
    'reviewed-59fa1779310195d2d6dada3fb176c8037b17af062cb2b692c57650f81b502653-copies-v1': '85ec25540d1a9605885a27b4dc8b101054a2044284a560635d646fd8b6dad95e',
    'reviewed-94b38f67c6bba66670a3d39bc9d53e9e7f822d95d31c23dc0979424168c152db-copies-v1': 'a614336898781c144508fd260b12f489be473445e6f010324c51b606783b6c73',
    'reviewed-b4393b3f9d497291f197db02d2175e7b99259d09c9af06208be337b6eab5b459-copies-v1': '79b9aa3304f6fd5673ea08b4b5737dd496a49da584c22e28a8858ce23307dd78',
}


def inventory(stores, pins):
    """Re-derive every location from the original immutable indexes."""
    keys = {}
    missing = set()
    for i, (name, fd) in enumerate(stores.items()):
        raw = single_file(fd, 'index.json')
        need(digest(raw) == pins[name], 'wrong index: ' + name)
        doc = parse(raw)
        if name == 'history-copies-v1':
            doc.pop('times')
        if name.startswith('reviewed-'):
            need(name == 'reviewed-' + doc['manifest_sha256'] + '-copies-v1', 'wrong manifest')
            doc = doc['copies']
        local = set()
        for rows in doc.values():
            check_rows(rows, {leaf: val[0] for leaf, val in rows.items()})
            for key, _, _, size in rows.values():
                need(re.fullmatch('[0-9a-f]{64}', key), 'bad object digest')
                length, owners = keys.setdefault(key, (size, []))
                need(length == size, 'inconsistent object size')
                if key not in local:
                    owners.append(i)
                    local.add(key)
        names = set(os.listdir(fd))
        need('index.json' in names and names - {'index.json'} <= local, 'unexpected entry: ' + name)
        missing.update((key, i) for key in local - names)
    return keys, missing


def blob(fd, leaf, expected=None):
    """Read a private file without following links or changing its access time."""
    st = os.stat(leaf, dir_fd=fd, follow_symlinks=False)
    attrs = metadata(st)
    need(st.st_size <= MAX_FILE and st.st_uid == os.geteuid() and st.st_gid == os.getegid()
         and (expected is None or attrs == expected), 'wrong metadata: ' + leaf)
    with os.fdopen(os.open(leaf, READ | os.O_NOATIME, dir_fd=fd), 'rb') as stream:
        current = os.fstat(stream.fileno())
        need(snapshot(st) == snapshot(current) and not os.listxattr(stream.fileno()), 'changed or extended blob')
        raw = stream.read(st.st_size + 1)
        need(len(raw) == st.st_size and snapshot(st) == snapshot(os.fstat(stream.fileno())),
             'changed while reading')
    return raw, attrs, snapshot(st)


def inspect(stores, saved, action, only, pins):
    keys, missing = inventory(stores, pins)
    fds = list(stores.values())
    pending, copies = [], {}
    for key, (size, owners) in sorted(keys.items()):
        primary = owners[0]
        compressed, first, _ = blob(fds[primary], key)
        decoder = zlib.decompressobj()
        data = decoder.decompress(compressed, size + 1)
        need(decoder.eof and not decoder.unused_data and len(data) == size and digest(data) == key,
             'wrong compressed object: ' + key)
        del data
        rows = [[primary, *first]]
        for i in owners[1:]:
            absent = (key, i) in missing
            if absent:
                need(saved is not None, 'missing original blob: ' + key)
                row = saved['blobs'][key][1][len(rows)]
                need(row[0] == i and row[3] == len(compressed) and len(row) == 4
                     and all(type(n) is int for n in row) and 0 <= row[1] <= 0o777
                     and 0 <= row[2] < 2**63, 'invalid saved metadata')
            else:
                payload, attrs, _ = blob(fds[i], key)
                need(payload == compressed, 'unequal compressed bytes: ' + key)
                row = [i, *attrs]
            rows.append(row)
            if ((action == 'retire' and not absent) or (action == 'restore' and absent)) and only in (None, i):
                pending.append((key, len(rows) - 1))
        copies[key] = [digest(compressed), rows]
    return dict(schema=1, indexes=pins, stores=list(stores), blobs=copies, **FLAGS), pending, len(missing)


def restore(staging, fd, key, data, attrs):
    """Stage an independent file outside every cache, then publish without clobbering."""
    temp = '.restore-cache-' + secrets.token_hex(16)
    out = os.open(temp, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600, dir_fd=staging)
    try:
        with os.fdopen(out, 'wb') as stream:
            stream.write(data)
            stream.flush()
            os.fchmod(out, attrs[0])
            os.utime(out, ns=(attrs[1], attrs[1]))
            os.fsync(out)
        need(blob(staging, temp, attrs)[0] == data, 'failed restore readback')
        rename = ctypes.CDLL(None, use_errno=True).renameat2
        rename.argtypes = (ctypes.c_int, ctypes.c_char_p, ctypes.c_int, ctypes.c_char_p, ctypes.c_uint)
        if rename(staging, os.fsencode(temp), fd, os.fsencode(key), 1):
            err = ctypes.get_errno()
            raise OSError(err, os.strerror(err))
    finally:
        try:
            os.unlink(temp, dir_fd=staging)
        except FileNotFoundError:
            pass


def change(staging, stores, plan, pending, retiring):
    fds = list(stores.values())
    touched = set()
    try:
        for key, offset in pending:
            checksum, rows = plan['blobs'][key]
            first, *source_attrs = rows[0]
            dest, *attrs = rows[offset]
            need(offset > 0 and first != dest, 'cannot change retained copy')
            data, _, _ = blob(fds[first], key, source_attrs)
            need(digest(data) == checksum, 'retained copy changed')
            fd = fds[dest]
            touched.add(fd)
            if retiring:
                current, _, sig = blob(fd, key, attrs)
                need(current == data and sig == snapshot(os.stat(key, dir_fd=fd, follow_symlinks=False)),
                     'changed before retirement')
                os.unlink(key, dir_fd=fd)
            else:
                restore(staging, fd, key, data, attrs)
    finally:
        for fd in touched:
            os.fsync(fd)
        if not retiring:
            os.fsync(staging)


def execute(action, checksum=None, apply=False, only=None, batch='initial'):
    need(batch in ('initial', 'worker') and PINS.keys().isdisjoint(WORKER_PINS)
         and PLAN != WORKER_PLAN, 'bad batch or overlapping recovery stores')
    pins, location = (PINS, PLAN) if batch == 'initial' else (WORKER_PINS, WORKER_PLAN)
    need(action in ('plan', 'retire', 'restore') and (action != 'plan' or not (checksum or apply or only))
         and (only is None or only in pins), 'bad action or store')
    with ExitStack() as stack:
        guard = stack.enter_context(directory(DEFAULT_LOCK.parent))
        lock = stack.enter_context(os.fdopen(os.open(DEFAULT_LOCK.name, READ, dir_fd=guard), 'rb'))
        metadata(os.fstat(lock.fileno()))
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        native = stack.enter_context(directory(NATIVE))
        fcntl.flock(native, fcntl.LOCK_EX | fcntl.LOCK_NB)
        cache = NATIVE / 'recovery'
        staging = stack.enter_context(directory(cache))
        stores = {k: stack.enter_context(directory(cache / k)) for k in sorted(pins)}
        need(len({os.fstat(fd).st_ino for fd in [staging, *stores.values()]}) == len(stores) + 1
             and all(os.fstat(fd).st_dev == os.fstat(staging).st_dev for fd in stores.values()),
             'aliased stores or different filesystems')
        raw = None
        if action != 'plan':
            with directory((REPO / location).parent) as parent:
                raw = single_file(parent, location.name)
            need(digest(raw) == checksum, 'wrong plan digest')
            git_bytes(REPO, location, checksum)
        selected = None if only is None else list(stores).index(only)
        plan, pending, absent = inspect(stores, None if raw is None else parse(raw), action, selected, pins)
        if action == 'plan':
            return plan
        need(encode(plan) + b'\n' == raw, 'plan differs from actual recovery set')
        if apply:
            for name, fd in stores.items():
                with directory(cache / name) as current:
                    need(os.path.samestat(os.fstat(fd), os.fstat(current)), 'moved store: ' + name)
            change(staging, stores, plan, pending, action == 'retire')
            after, residual, count = inspect(stores, plan, action, selected, pins)
            need(after == plan and not residual and count == absent + (1 if action == 'retire' else -1) * len(pending),
                 'unexpected final inventory')
        return dict(action=action, only=only, applied=apply, plan_sha256=checksum, stores=len(stores),
                    retained=len(plan['blobs']), missing_before=absent, changes=len(pending),
                    compressed_bytes=sum(plan['blobs'][k][1][i][-1] for k, i in pending), **FLAGS)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('plan', 'retire', 'restore'))
    parser.add_argument('--sha256')
    parser.add_argument('--batch', choices=('initial', 'worker'), default='initial')
    parser.add_argument('--only', choices=sorted(PINS.keys() | WORKER_PINS.keys()))
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    sys.stdout.buffer.write(encode(execute(args.action, args.sha256, args.apply, args.only, args.batch)) + b'\n')
