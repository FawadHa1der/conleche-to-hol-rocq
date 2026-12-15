#!/usr/bin/env python3
"""Reproduce the pinned Linux Topkg 1.1.1 compiler annotations.

OCamlbuild 0.16.1 visits include directories in filesystem order. CMT files
record the compiler arguments. Run the pinned compiler with the original
include order and use OCaml's BUILD_PATH_PREFIX_MAP for the private build.
Keep both versions and a comparison record. No proof acceptance is implied.
"""
import argparse
from datetime import datetime, timezone
import fcntl
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import tarfile
import tempfile

BASE = Path('/workspace/.proof-native')
PREFIX = BASE / 'opam/conleche-linux'
LOCK = Path('/workspace/.proof-linux/proof.lock')
INVENTORY = Path(__file__).resolve().with_name('linux-full-toolchain-inventory-v1.json')
INVENTORY_SHA256 = 'd84dda8a18059465e9424b3c8cd5acc0cb32756962ca1260806c7faab7302c25'
ARCHIVE_SHA512 = (
    'c36c549a362ddf5b7fe3f6ff91c79b7ab531c43633bb9737576370bcbd69db7e'
    '1625d247c278a869b503d45a175e9753231ccf595e5bfa4e3b7e2602ac3d3b42'
)
INCLUDES = ('src', 'src-bin', 'test', 'src-care')


def check(data, expected, label, algo='sha256'):
    observed = hashlib.new(algo, data).hexdigest()
    if observed != expected:
        raise ValueError(f'{label}: expected {expected}, got {observed}')


def inventory():
    hashes = {}
    for directory in ('bin', 'lib'):
        for path in sorted((PREFIX / directory).rglob('*')):
            if path.is_file():
                with path.open('rb') as stream:
                    hashes[str(path.relative_to(PREFIX))] = hashlib.file_digest(stream, 'sha256').hexdigest()
    return hashes


def differences(current, expected):
    if current.keys() != expected.keys():
        raise ValueError('Missing or extra files in switch bin/lib')
    wrong = {name: digest for name, digest in current.items() if digest != expected[name]}
    for name in wrong:
        if Path(name).parent != Path('lib/topkg') or not name.endswith(('.cmt', '.cmti')):
            raise ValueError('Unexpected inventory difference: ' + name)
    return wrong


def sources(expected):
    archive = BASE / 'opam/download-cache/sha512/c3' / ARCHIVE_SHA512
    data = archive.read_bytes()
    check(data, ARCHIVE_SHA512, archive, 'sha512')
    with tarfile.open(fileobj=io.BytesIO(data), mode='r:bz2') as tar:
        def read(rel):
            return tar.extractfile('topkg-1.1.1/' + rel).read()

        # Follow the bootstrap order in the original package.
        modules = re.findall(r'^#mod_use "(topkg\w*)\.ml"', read('pkg/pkg.ml').decode(), re.M)
        files = {name + ext: read('src/' + name + ext)
                 for name in modules for ext in ('.mli', '.ml')}
    annotations = {name + ext for name in modules for ext in ('.cmti', '.cmt')}
    pinned = {Path(name).name for name in expected
              if name.startswith('lib/topkg/') and name.endswith(('.cmti', '.cmt'))}
    if len(modules) != 20 or len(annotations) != 40 or annotations != pinned:
        raise ValueError('Module list disagrees with recorded annotation set')
    for name, content in files.items():
        check(content, expected['lib/topkg/' + name], name)
    print('Verified pinned Topkg archive and all 40 sources', flush=True)
    return modules, files


def rebuild(stage, expected, modules, files, lock_fd):
    logical = PREFIX / '.opam-switch/build/topkg.1.1.1/_build'
    env = {
        'PATH': str(PREFIX / 'bin') + ':/usr/bin:/bin',
        'LC_ALL': 'C',
        'BUILD_PATH_PREFIX_MAP': f'{logical}={stage}',
    }
    print(f'Stage {stage}\nBUILD_PATH_PREFIX_MAP={env["BUILD_PATH_PREFIX_MAP"]}', flush=True)
    for subdir in INCLUDES:
        (stage / subdir).mkdir()
    for name, data in files.items():
        (stage / 'src' / name).write_bytes(data)
    command = ['ocamlc.opt', '-c', '-g', '-bin-annot', '-safe-string']
    for subdir in INCLUDES:
        command.extend(['-I', subdir])
    for name in modules:
        for source, output, annot in (('.mli', '.cmi', '.cmti'), ('.ml', '.cmo', '.cmt')):
            argv = command + ['-o', 'src/' + name + output, 'src/' + name + source]
            print(shlex.join(argv), flush=True)
            subprocess.run(argv, env=env, cwd=stage, check=True, pass_fds=(lock_fd,))
            check((stage / 'src' / (name + annot)).read_bytes(),
                  expected['lib/topkg/' + name + annot], name + annot)
    check((stage / 'src/topkg.cmi').read_bytes(), expected['lib/topkg/topkg.cmi'], 'topkg.cmi')


def sync_annotations(stage, current, expected):
    wrong = differences(current, expected)
    if not wrong:
        return
    saved = stage / 'initial-annotations'
    saved.mkdir()
    # Prepare every replacement and rollback copy before changing the first
    # installed file. Keep the temporary files on the switch filesystem.
    with tempfile.TemporaryDirectory(dir=PREFIX, prefix='.topkg-') as tmp:
        work = Path(tmp)
        for name, digest in wrong.items():
            out = PREFIX / name
            if out.resolve(strict=True) != out or not out.is_file():
                raise ValueError('Expected a regular annotation file: ' + name)
            data = (stage / 'src' / out.name).read_bytes()
            check(data, expected[name], name)
            new = work / out.name
            new.write_bytes(data)
            new.chmod(out.stat().st_mode & 0o777)
            original = saved / out.name
            shutil.copy2(out, original)
            check(original.read_bytes(), digest, original)
            shutil.copy2(original, work / ('old-' + out.name))
        if inventory() != current:
            raise ValueError('Switch changed during rebuild')

        pending = []
        try:
            for name in wrong:
                out = PREFIX / name
                pending.append(out)
                os.replace(work / out.name, out)
            if inventory() != expected:
                raise ValueError('Different bin/lib inventory after replacement')
            receipt = {
                'original_annotation_sha256': wrong,
                'staged_annotation_sha256': {name: expected[name] for name in wrong},
                'matches': len(expected),
                'recorded_utc': datetime.now(timezone.utc).isoformat(),
                'proof_acceptance': False,
                'full_port_complete': False,
            }
            record = stage / 'comparison.tmp'
            record.write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
            record.replace(stage / 'comparison.json')
        except BaseException:
            failed = []
            for out in reversed(pending):
                try:
                    os.replace(work / ('old-' + out.name), out)
                except OSError:
                    failed.append(out.name)
            if failed:
                raise RuntimeError(f'Rollback failed for {failed}. Originals preserved at {saved}')
            raise
    print(f'Preserved and replaced {len(wrong)} compiler annotations. All {len(expected)} files match.')


def run(args, lock_fd):
    data = args.inventory.read_bytes()
    check(data, INVENTORY_SHA256, args.inventory)
    manifest = json.loads(data)
    if Path(manifest['prefix']) != PREFIX:
        raise ValueError('Unexpected switch prefix')
    expected = manifest['sha256']
    current = inventory()
    wrong = differences(current, expected)
    if not wrong and not args.check_inputs:
        print(f'All {len(expected)} files already match. No changes.')
        return
    modules, files = sources(expected)
    if args.check_inputs:
        return
    parent = args.stage_parent.resolve()
    if parent.is_relative_to(PREFIX) or set(str(parent)) & {'%', ':', '='}:
        raise ValueError('Use a stage parent outside the switch without %, : or =')
    parent.mkdir(parents=True, exist_ok=True)
    stage = Path(tempfile.mkdtemp(dir=parent, prefix='topkg-rebuild-'))
    rebuild(stage, expected, modules, files, lock_fd)
    sync_annotations(stage, current, expected)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inventory', type=Path, default=INVENTORY)
    parser.add_argument('--stage-parent', type=Path, default=BASE / 'cloud-bootstrap')
    parser.add_argument('--check-inputs', action='store_true', help='Verify inputs without compiling')
    parser.add_argument('--lock-fd', type=int, help='Inherited proof.lock descriptor from installer')
    args = parser.parse_args(argv)
    LOCK.parent.mkdir(parents=True, exist_ok=True)
    # Duplicating the inherited descriptor keeps the installer's lock alive.
    fd = os.dup(args.lock_fd) if args.lock_fd is not None else os.open(
        LOCK, os.O_WRONLY | os.O_CREAT | os.O_NOFOLLOW, 0o600)
    try:
        if LOCK.is_symlink() or not LOCK.is_file() or not os.path.samestat(LOCK.stat(), os.fstat(fd)):
            raise ValueError('Expected the shared proof.lock descriptor')
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        run(args, fd)
    finally:
        os.close(fd)


if __name__ == '__main__':
    main()
