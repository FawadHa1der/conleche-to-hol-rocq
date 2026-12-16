#!/usr/bin/env python3
"""Reversible storage for redundant .vo copies from closed startup retries.

Never touch the final compiler origin, a newly compiled file, a direct
compiler input, or any archived evidence. Run outside all proof jobs.
"""
import argparse
import ctypes
import os
import secrets
import stat
import zlib
from pathlib import Path

import restore_rocq_origins as origins
import rocq_diagnostic_archive as retry
from rocq_diagnostic_archive import digest, need, parse

RUNS = tuple(origins.STARTUP_RUNS[:-1])
STORE = origins.BASE / 'recovery' / 'startup-copies-v1'


def select(name, tree):
    result = parse(tree['result.json'].data)
    need(name in RUNS and result['status'] == 'failed' and result['compile_only'] is True
         and result['recursive_kernel_checked'] is False, 'not a failed startup diagnostic')
    folder = origins.BASE / name
    protected = set()
    for ref in result['commands']:
        local = Path(ref['receipt']).relative_to(folder)
        rc = parse(tree[str(local)].data)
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
    data = stream.decompress(retry.read_at(fd, key), retry.MAX_FILE + 1)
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


def archived(base, pins, name):
    key = name + '/build.retry.xz'
    root, tree = retry.decode(base, retry.V4, retry.read_path(origins.EV / key, pins[key]))
    need(root == name, 'archive root mismatch')
    retry.validate(name, tree)
    return tree


def run(args, store_path):
    saving = args.action == 'save'
    need(saving == (args.index_sha256 is None), 'supply the saved index hash except for save')
    pins = origins.startup_archives()
    _, base = retry.read_base(retry.read_path(
        origins.EV / 'agua-pending-erec-suffix-v4/build.tar.gz', retry.V4))
    if saving:
        store_path.mkdir(mode=0o700)
        with retry.directory(store_path.parent) as parent:
            os.fsync(parent)
        index = {}
    else:
        index = parse(retry.read_path(store_path / 'index.json', args.index_sha256))
        need(set(index) == set(RUNS), 'different startup selection')
    seen, checked = set(), {}
    with retry.directory(store_path) as store:
        for name in RUNS:
            tree = archived(base, pins, name)
            candidates = select(name, tree)
            with retry.directory(origins.BASE / name) as source:
                actual, objects = retry.scan_fd(source, objects=True)
                matches(tree, actual, args.action)
                if not saving:
                    objects = {**candidates, **objects}
                retry.validate(name, actual, objects)
                del actual
                if saving:
                    index[name] = collect(source, store, candidates, seen)
                rows = index[name]
                check_rows(rows, candidates)
                verify(source, store, rows, args.action, checked)
                update(source, store, rows, args.action, tree[''].mtime)
                if args.action in ('restore', 'compact'):
                    actual, objects = retry.scan_fd(source, objects=True)
                    need(actual == tree, 'changed non-object tree')
                    if args.action == 'compact':
                        need(not objects.keys() & candidates.keys(), 'unexpected remaining copy')
                        objects.update(candidates)
                    retry.validate(name, actual, objects)
                    del actual
            print(name, len(rows), sum(v[-1] for v in rows.values()), flush=True)
            del tree
        if saving:
            raw = retry.encode(index)
            save(store, 'index.json', raw)
            os.fsync(store)
            print('Index SHA256', digest(raw))
    print(args.action, sum(map(len, index.values())), 'copies,', len(checked), 'unique objects,',
          sum(row[-1] for rows in index.values() for row in rows.values()), 'bytes')
    print('full_port_complete=false')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['save', 'check', 'compact', 'restore'])
    parser.add_argument('--index-sha256')
    parser.add_argument('--generation', type=int, default=1,
                        help='use a fresh positive integer to retry an interrupted save')
    args = parser.parse_args()
    need(0 < args.generation < 10000, 'invalid generation')
    store_path = STORE.with_name('startup-copies-v' + str(args.generation))
    if args.action == 'compact':
        run(argparse.Namespace(action='check', index_sha256=args.index_sha256), store_path)
    run(args, store_path)


if __name__ == '__main__':
    main()
