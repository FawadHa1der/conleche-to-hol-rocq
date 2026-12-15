#!/usr/bin/env python3
"""Stage a reproducible Topkg 1.1.1 annotation rebuild without modifying opam.

Run while no other install or proof job is active. OCamlbuild traverses the
package directories in filesystem order. Preserve the original order of the
four include directories and use OCaml's BUILD_PATH_PREFIX_MAP to build in a
private tree with the original opam build directory as the logical path.
All outputs are unmodified ocamlc.opt files. No installation is performed.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shlex
import subprocess
import tarfile
import tempfile

BASE = Path('/workspace/.proof-native')
PREFIX = BASE / 'opam/conleche-linux'
ARCHIVE_SHA512 = (
    'c36c549a362ddf5b7fe3f6ff91c79b7ab531c43633bb9737576370bcbd69db7e'
    '1625d247c278a869b503d45a175e9753231ccf595e5bfa4e3b7e2602ac3d3b42'
)
INVENTORY_SHA256 = 'd84dda8a18059465e9424b3c8cd5acc0cb32756962ca1260806c7faab7302c25'
INCLUDES = ('src', 'src-bin', 'test', 'src-care')


def check(data, expected, label, algo='sha256'):
    observed = hashlib.new(algo, data).hexdigest()
    if observed != expected:
        raise ValueError(f'{label}: expected {expected}, got {observed}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inventory', type=Path,
                        default=BASE / 'recovery/linux-full-toolchain-inventory-v1.json')
    parser.add_argument('--stage-parent', type=Path, default=BASE / 'topkg-study')
    parser.add_argument('--check-inputs', action='store_true')
    args = parser.parse_args()
    inventory = args.inventory.read_bytes()
    check(inventory, INVENTORY_SHA256, args.inventory)
    manifest = json.loads(inventory)
    if Path(manifest['prefix']) != PREFIX:
        raise ValueError('Unexpected switch prefix')
    expected = manifest['sha256']
    check((PREFIX / 'bin/ocamlc.opt').read_bytes(), expected['bin/ocamlc.opt'], 'ocamlc.opt')
    archive = BASE / 'opam/download-cache/sha512/c3' / ARCHIVE_SHA512
    check(archive.read_bytes(), ARCHIVE_SHA512, archive, 'sha512')
    with tarfile.open(archive, 'r:bz2') as tar:
        def read(rel):
            return tar.extractfile('topkg-1.1.1/' + rel).read()

        # Use upstream's own bootstrap order. Each interface precedes its body.
        modules = re.findall(r'^#mod_use "(topkg\w*)\.ml"', read('pkg/pkg.ml').decode(), re.M)
        sources = {name + ext: read('src/' + name + ext)
                   for name in modules for ext in ('.mli', '.ml')}
    annotations = {name + ext for name in modules for ext in ('.cmti', '.cmt')}
    pinned_annotations = {Path(name).name for name in expected
                          if name.startswith('lib/topkg/') and name.endswith(('.cmti', '.cmt'))}
    if len(modules) != 20 or len(annotations) != 40 or annotations != pinned_annotations:
        raise ValueError('Module list disagrees with recorded annotation set')
    for name, data in sources.items():
        check(data, expected['lib/topkg/' + name], name)
    print('Verified locked compiler, source archive and 40 sources', flush=True)
    if args.check_inputs:
        return
    stage = Path(tempfile.mkdtemp(dir=args.stage_parent.resolve(), prefix='rebuild-'))
    logical = PREFIX / '.opam-switch/build/topkg.1.1.1/_build'
    if set(str(stage)) & {'%', ':', '='}:
        raise ValueError('stage parent must not contain %, : or =')
    env = {
        'PATH': str(PREFIX / 'bin') + ':/usr/bin:/bin',
        'LC_ALL': 'C',
        'BUILD_PATH_PREFIX_MAP': f'{logical}={stage}',
    }
    print(f'Stage {stage}\nBUILD_PATH_PREFIX_MAP={env["BUILD_PATH_PREFIX_MAP"]}', flush=True)
    for subdir in INCLUDES:
        (stage / subdir).mkdir()
    for name, data in sources.items():
        (stage / 'src' / name).write_bytes(data)
    command = ['ocamlc.opt', '-c', '-g', '-bin-annot', '-safe-string']
    for subdir in INCLUDES:
        command.extend(['-I', subdir])
    for name in modules:
        for source, output, annot in (('.mli', '.cmi', '.cmti'), ('.ml', '.cmo', '.cmt')):
            argv = command + ['-o', 'src/' + name + output, 'src/' + name + source]
            print(shlex.join(argv), flush=True)
            subprocess.run(argv, env=env, cwd=stage, check=True)
            check((stage / 'src' / (name + annot)).read_bytes(),
                  expected['lib/topkg/' + name + annot], name + annot)
    check((stage / 'src/topkg.cmi').read_bytes(), expected['lib/topkg/topkg.cmi'], 'topkg.cmi')
    print('Verified topkg.cmi and all 40 staged annotations against the original inventory.')
    print(f'STAGED_SRC={stage / "src"}')


if __name__ == '__main__':
    main()
