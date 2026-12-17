#!/usr/bin/env python3
"""Reversible storage for redundant .vo copies from closed failed retries.

Never touch the final compiler origin, a newly compiled file, a direct
compiler input, or any archived evidence. Run outside all proof jobs.

Restore --batch main-closed before selecting Race v2, Drain v1, or
Verdict v5 as a direct compiler origin or checking their entire lineage.
Drain selected Race directly. The retained copies include every object
named by a compiler command in these three directories.
"""
import argparse
import ctypes
import os
import re
import secrets
import stat
import zlib
from pathlib import Path

import restore_rocq_origins as origins
import rocq_diagnostic_archive as retry
from rocq_diagnostic_archive import digest, need, parse

RUNS = tuple(origins.STARTUP_RUNS[:-1])
STORE = origins.BASE / 'recovery' / 'startup-copies-v1'
MANIFESTS = Path(__file__).absolute().with_name('retry-manifests')
SHA256 = re.compile(r'[a-f0-9]{64}')
RETRY_NAME = re.compile(r'[a-z][a-z0-9]*(?:-[a-z0-9]+)+-v[1-9][0-9]*')
# Explicit lists, never infer eligibility from the set of working directories.
# Each batch has independent cache generations and indexes.
BRANCHES = (
    'agua-guards-and-map-v2', 'agua-guards-and-map-v3',
    'agua-ordered-workers-v1', 'agua-ordered-workers-v2',
    'agua-pending-block-check-v1', *(f'agua-pending-erec-suffix-v{i}' for i in range(5, 9)),
    'agua-pending-rich-queue-v1', 'agua-pending-two-writers-v1',
    'agua-pending-value-calls-v1', 'agua-pending-worker-v1',
    'agua-worker-block-local-v1', 'agua-worker-core-local-v2', 'agua-worker-core-local-v3',
    'x64-main-read-local-v1', 'x64-main-read-local-v2',
)
HISTORY = ('agua-elf-tail-queue-v1', *(f'agua-pending-erec-suffix-v{i}' for i in (2, 3, 4)),
           *(f'agua-elf-main-return-v{i}' for i in (1, 3, 4)))
MAIN_CLOSED = ('main-stop-race-v2', 'main-stop-install-drain-v1', 'agua-pending-verdict-v5')
BATCHES = {'startup': RUNS, 'branches': BRANCHES, 'history': HISTORY, 'main-closed': MAIN_CLOSED}
FULL_ARCHIVES = ('history', 'main-closed')
PINS = {
    'main-closed': '4bdf7168e2144d7e731fc4913b97b1050ef04bff566d8506cdbe741d10c5363d',
    'branches': '14018ebe9171c9fa9aae3e2b972472a6ec7d4a3a0ac89cadead2a5fcca9c2353',
    'history': '9215a853292e91fd71f9c4b0ff25cc49fd47cc94b80fadc26972dc776a1960b7',
}


def archive_pins(batch):
    if batch == 'startup':
        return origins.startup_archives()
    if batch in FULL_ARCHIVES:
        keys = [n + '/build.tar.gz' for n in BATCHES[batch]]
        pins = {k: (origins.EV / (k + '.sha256')).read_text().split()[0] for k in keys}
    else:
        # v7 and three other copy-only retries are absent from the cold
        # recovery catalog. Bind all eighteen directly to the reviewed pins.
        retries = parse((origins.EV / 'rocq-retry-archive-v1/summary.json').read_bytes())['retries']
        early = {row['build']:row for row in retries}
        pins = {}
        for name in BRANCHES:
            record = early[name] if name in early else parse((origins.EV / name / 'archive.json').read_bytes())
            need(record['build'] == name, 'archive name mismatch')
            pins[name + '/build.retry.xz'] = record['archive_sha256']
    raw = ''.join(f'{k} {pins[k]}\n' for k in sorted(pins)).encode()
    need(digest(raw) == PINS[batch], 'changed closed archive selection')
    return pins


def single_file(parent, leaf, limit=retry.MAX_FILE):
    """Require an independent regular file, including in the recovery store."""
    st = os.stat(retry.component(leaf), dir_fd=parent, follow_symlinks=False)
    metadata(st)
    return retry.read_at(parent, leaf, st, limit)


def pinned_file(path, checksum):
    with retry.directory(path.parent) as directory:
        data = single_file(directory, path.name)
    need(digest(data) == checksum, 'archive hash mismatch: ' + path.name)
    return data


def manifest_pins(checksum):
    """Only the reviewed digest selects the manifest and recovery namespace."""
    need(isinstance(checksum, str) and SHA256.fullmatch(checksum), 'invalid manifest SHA256')
    with retry.directory(MANIFESTS) as directory:
        raw = single_file(directory, checksum + '.json', 128 << 10)
    need(digest(raw) == checksum, 'manifest hash mismatch')
    rows = parse(raw)
    need(type(rows) is dict and 0 < len(rows) <= 256, 'invalid manifest size or type')
    reserved = {origins.STARTUP, origins.ORDERED, origins.QUEUE, *origins.AUDIT_ORIGINS}
    for group in BATCHES.values():
        reserved.update(group)
    for name, pin in rows.items():
        need(len(name) <= 192 and RETRY_NAME.fullmatch(name) and name not in reserved,
             'invalid or reserved retry name')
        need(isinstance(pin, str) and SHA256.fullmatch(pin), 'invalid retry SHA256')
    need(len(set(rows.values())) == len(rows), 'duplicate retry digest')
    pins = {}
    for name, pin in sorted(rows.items()):
        with retry.directory(origins.EV / name) as directory:
            record = parse(single_file(directory, 'archive.json', 128 << 10))
        need(type(record) is dict and record.get('build') == name
             and record.get('base_sha256') == retry.V4 and record.get('archive_sha256') == pin
             and all(record.get(key) is False for key in retry.FLAGS), 'published retry mismatch: ' + name)
        pins[name + '/build.retry.xz'] = pin
    return tuple(sorted(rows)), pins


def select(name, tree, batch='startup', *, reviewed=None):
    result = parse(tree['result.json'].data)
    names = BATCHES[batch] if reviewed is None else reviewed
    need(name in names and result['status'] == 'failed' and result['compile_only'] is True
         and result['recursive_kernel_checked'] is False, 'not a failed diagnostic in this batch')
    folder = origins.BASE / name
    protected = set()
    for ref in result['commands']:
        local = Path(ref['receipt']).relative_to(folder)
        rc = parse(tree[str(local)].data)
        # The full archive verifier already checks the exact staged input
        # set. Refuse a cross-directory object reference in this batch too.
        if batch == 'main-closed':
            need(all(Path(p).parent == folder for p in (*rc['inputs'], *rc['expected_outputs'])
                     if p.endswith('.vo')), 'external command object')
        protected.update(rc['inputs'])
        protected.update(rc['expected_outputs'])
    candidates = {}
    for module in result['reused_modules']:
        marker = parse(tree['compiled/' + module + '.json'].data)
        need(marker['kind'] == 'reused_successful_linux_compile' and marker['module'] == module,
             'unexpected copy marker')
        leaf = module + '.vo'
        if str(folder / leaf) not in protected:
            candidates[leaf] = marker['object_sha256']
    return candidates


def metadata(st):
    need(stat.S_ISREG(st.st_mode) and st.st_nlink == 1 and not st.st_mode & 0o7000,
         'unsafe copy')
    return [stat.S_IMODE(st.st_mode), st.st_mtime_ns, st.st_size]


def copy_data(fd, leaf, key, meta=None):
    st = os.stat(leaf, dir_fd=fd, follow_symlinks=False)
    fields = metadata(st)
    data = retry.read_at(fd, leaf, st)
    need(digest(data) == key and (meta is None or fields == meta), 'changed copy: ' + leaf)
    return fields, data


def load_blob(fd, key):
    stream = zlib.decompressobj()
    data = stream.decompress(single_file(fd, key), retry.MAX_FILE + 1)
    need(stream.eof and not stream.unused_data and len(data) <= retry.MAX_FILE
         and digest(data) == key, 'wrong compressed object')
    return data


def save(fd, leaf, data):
    retry.create_file(fd, leaf, data)
    with os.fdopen(os.open(leaf, retry.READ, dir_fd=fd), 'rb') as f:
        os.fsync(f.fileno())


def collect(source, store, candidates, seen):
    rows = {}
    for leaf, key in sorted(candidates.items()):
        fields, data = copy_data(source, leaf, key)
        if key not in seen:
            save(store, key, zlib.compress(data, 3))
            need(load_blob(store, key) == data, 'compression changed contents')
            seen.add(key)
        rows[leaf] = [key, *fields]
    return rows


def check_rows(rows, candidates):
    need(rows.keys() == candidates.keys(), 'cache roster mismatch')
    for leaf, (key, mode, mtime, size) in rows.items():
        need(leaf.endswith('.vo') and retry.component(leaf) == leaf and key == candidates[leaf]
             and type(mode) is int and 0 <= mode <= 0o777
             and type(mtime) is int and 0 <= mtime < 2**63
             and type(size) is int and 0 <= size <= retry.MAX_FILE, 'invalid cache entry')


def verify(source, store, rows, action, seen):
    for leaf, (key, *meta) in rows.items():
        if key not in seen:
            seen[key] = len(load_blob(store, key))
        need(seen[key] == meta[-1], 'size mismatch')
        try:
            copy_data(source, leaf, key, meta)
        except FileNotFoundError:
            need(action in ('restore', 'check', 'compact'), 'missing copy: ' + leaf)


def matches(tree, actual, action):
    # An interrupted unlink/rename may have advanced the root mtime. Only
    # restore may repair this, after validating every surviving object.
    if action == 'restore' and tree[''].mode == actual[''].mode:
        actual[''] = tree['']
    need(tree == actual, 'non-object tree changed')


def history_times(tree, actual, action, saved=None):
    """Legacy tar timestamps can be whole seconds or pass through a float.

    Bind the original nanoseconds in the trusted index. All paths, contents
    and modes must still match the pinned full archive exactly. After save,
    only restore can repair a changed root time, just as with compact retries.
    """
    need(tree.keys() == actual.keys(), 'different historical paths')
    stamp = actual[''].mtime if saved is None else saved['root_ns']
    need(type(stamp) is int and 0 <= stamp < 2**63, 'invalid historical root time')
    times = {}
    for key, archived_entry in tree.items():
        item = actual[key]
        mt = stamp if key == '' and action == 'restore' else item.mtime
        old = archived_entry.mtime
        need((item.mode, item.data) == (archived_entry.mode, archived_entry.data)
             and (abs(mt - old) <= 256 or (old % 10**9 == 0 and old <= mt < old + 10**9)),
             'historical tree differs: ' + key)
        times[key] = mt
    record = {'root_ns': times[''], 'times_sha256': digest(retry.encode(times))}
    need(saved is None or record == saved, 'historical times changed')
    return record


def publish(source, store, leaf, key, mode, mtime, size):
    # A partial write must not occupy a real object name. Keep the scratch
    # file in the cache until the entire write is durable and verified.
    staged = 'restore-' + secrets.token_hex(16)
    payload = load_blob(store, key)
    fd = os.open(staged, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
                 0o600, dir_fd=store)
    try:
        with os.fdopen(fd, 'wb') as out:
            out.write(payload)
            out.flush()
            retry.set_meta(fd, retry.Entry(mode, mtime, None))
            os.fsync(fd)
        copy_data(store, staged, key, [mode, mtime, size])
        # Linux renameat2(RENAME_NOREPLACE) is atomic even if a different
        # process creates the target after our absence check.
        rename = ctypes.CDLL(None, use_errno=True).renameat2
        rename.argtypes = [ctypes.c_int, ctypes.c_char_p, ctypes.c_int, ctypes.c_char_p,
                           ctypes.c_uint]
        if rename(store, os.fsencode(staged), source, os.fsencode(retry.component(leaf)), 1):
            err = ctypes.get_errno()
            raise OSError(err, os.strerror(err))
    finally:
        try:
            os.unlink(staged, dir_fd=store)
        except FileNotFoundError:
            pass


def update(source, store, rows, action, stamp):
    if action not in ('compact', 'restore'):
        return
    try:
        for leaf, (key, mode, mtime, size) in rows.items():
            try:
                copy_data(source, leaf, key, [mode, mtime, size])
            except FileNotFoundError:
                if action == 'compact':
                    continue
                publish(source, store, leaf, key, mode, mtime, size)
                copy_data(source, leaf, key, [mode, mtime, size])
            else:
                if action == 'compact':
                    os.unlink(leaf, dir_fd=source)
    finally:
        os.utime(source, ns=(stamp, stamp))
        os.fsync(source)


def archived(base, pins, name, read=retry.read_path):
    if name in HISTORY or name in MAIN_CLOSED:
        key = name + '/build.tar.gz'
        root, tree = retry.read_base(read(origins.EV / key, pins[key]))
    else:
        key = name + '/build.retry.xz'
        root, tree = retry.decode(base, retry.V4, read(origins.EV / key, pins[key]))
    need(root == name, 'archive root mismatch')
    retry.validate(name, tree)
    return tree


def run(args, store_path):
    saving = args.action == 'save'
    need(saving == (args.index_sha256 is None), 'supply the saved index hash except for save')
    batch, manifest = args.batch, getattr(args, 'manifest_sha256', None)
    if manifest is None:
        names, pins = BATCHES[batch], archive_pins(batch)
        read = pinned_file if batch == 'main-closed' else retry.read_path
    else:
        need(batch is None, 'select either a manifest or a fixed batch')
        names, pins = manifest_pins(manifest)
        read = pinned_file
    base = None
    if batch not in FULL_ARCHIVES:
        _, base = retry.read_base(read(
            origins.EV / 'agua-pending-erec-suffix-v4/build.tar.gz', retry.V4))
    times = {}
    if saving:
        with retry.directory(store_path.parent) as parent:
            os.mkdir(retry.component(store_path.name), 0o700, dir_fd=parent)
            os.fsync(parent)
        index = {}
    else:
        with retry.directory(store_path) as store:
            raw = single_file(store, 'index.json')
        need(digest(raw) == args.index_sha256, 'index hash mismatch')
        index = parse(raw)
        if manifest is not None:
            need(type(index) is dict and set(index) == {'manifest_sha256', 'copies'}
                 and index['manifest_sha256'] == manifest and type(index['copies']) is dict,
                 'different cache manifest')
            index = index['copies']
        if batch in FULL_ARCHIVES:
            times = index.pop('times')
            need(set(times) == set(names), 'different historical time roster')
        need(set(index) == set(names), 'different cache selection')
    seen, checked = set(), {}
    with retry.directory(store_path) as store:
        for name in names:
            tree = archived(base, pins, name, read)
            candidates = select(name, tree, batch, reviewed=names if manifest is not None else None)
            with retry.directory(origins.BASE / name) as source:
                actual, objects = retry.scan_fd(source, objects=True)
                if batch in FULL_ARCHIVES:
                    times[name] = history_times(tree, actual, args.action, None if saving else times[name])
                    stamp = times[name]['root_ns']
                else:
                    matches(tree, actual, args.action)
                    stamp = tree[''].mtime
                if not saving:
                    objects = {**candidates, **objects}
                retry.validate(name, actual, objects)
                del actual
                if saving:
                    index[name] = collect(source, store, candidates, seen)
                rows = index[name]
                check_rows(rows, candidates)
                verify(source, store, rows, args.action, checked)
                update(source, store, rows, args.action, stamp)
                if args.action in ('restore', 'compact'):
                    actual, objects = retry.scan_fd(source, objects=True)
                    if batch in FULL_ARCHIVES:
                        history_times(tree, actual, 'check', times[name])
                    else:
                        need(actual == tree, 'changed non-object tree')
                    if args.action == 'compact':
                        need(not objects.keys() & candidates.keys(), 'unexpected remaining copy')
                        objects.update(candidates)
                    retry.validate(name, actual, objects)
                    del actual
            print(name, len(rows), sum(v[-1] for v in rows.values()), flush=True)
            del tree
        if saving:
            record = dict(index, times=times) if batch in FULL_ARCHIVES else index
            if manifest is not None:
                record = {'manifest_sha256': manifest, 'copies': index}
            raw = retry.encode(record)
            need(len(raw) <= retry.MAX_FILE, 'oversized recovery index')
            save(store, 'index.json', raw)
            os.fsync(store)
            need(single_file(store, 'index.json') == raw, 'recovery index write mismatch')
            print('Index SHA256', digest(raw))
    print(args.action, sum(map(len, index.values())), 'copies,', len(checked), 'unique objects,',
          sum(row[-1] for rows in index.values() for row in rows.values()), 'bytes')
    print('full_port_complete=false')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['save', 'check', 'compact', 'restore'])
    parser.add_argument('--index-sha256')
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument('--batch', choices=BATCHES, help='fixed retry group (default startup)')
    selection.add_argument('--manifest-sha256',
                           help='reviewed digest of retry-manifests/<digest>.json')
    parser.add_argument('--generation', type=int, default=1,
                        help='use a fresh positive integer to retry an interrupted save')
    args = parser.parse_args()
    need(0 < args.generation < 10000, 'invalid generation')
    if args.manifest_sha256 is None:
        args.batch = args.batch or 'startup'
        prefix = args.batch
    else:
        need(SHA256.fullmatch(args.manifest_sha256), 'invalid manifest SHA256')
        prefix = 'reviewed-' + args.manifest_sha256
    store_path = STORE.with_name(prefix + '-copies-v' + str(args.generation))
    if args.action == 'compact':
        run(argparse.Namespace(**{**vars(args), 'action': 'check'}), store_path)
    run(args, store_path)


if __name__ == '__main__':
    main()
