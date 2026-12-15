#!/usr/bin/env python3
"""Restore archived Linux inputs for HOL trials, knot replay and x64 generators.

No compiler is run. Use the corresponding proof driver's input checks after
restoration. Only regular files in explicitly selected directories are copied.
"""
import argparse
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import subprocess
import tarfile

from recover_hol_sources import ARCHIVE_SHA256

CLOUD = Path(__file__).resolve().parent
EVIDENCE = CLOUD / 'evidence'
ROOT = CLOUD.parents[2] / '.proof-native'
HOL_ARCHIVE = 'hol-light_3.1.0+git20260619.orig.tar.xz'


def hol_source(root):
    """The original link and replay also pin the loose Debian source archive."""
    folder = root / 'hol-source-downloads'
    path = folder / HOL_ARCHIVE
    if root.is_symlink() or folder.is_symlink() or path.is_symlink():
        raise ValueError('symlink in HOL source destination')
    if not path.exists():
        url = 'https://deb.debian.org/debian/pool/main/h/hol-light/' + HOL_ARCHIVE
        data = subprocess.check_output(['curl', '--fail', '--silent', '--show-error',
                                        '--max-time', '120', '--retry', '2', url])
        if hashlib.sha256(data).hexdigest() != ARCHIVE_SHA256:
            raise ValueError('unexpected HOL source download')
        folder.mkdir(parents=True, exist_ok=True)
        with path.open('xb') as stream:
            stream.write(data)
    if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != ARCHIVE_SHA256:
        raise ValueError(f'preserving conflicting HOL source archive {path}')
    return dict(path=str(path), sha256=ARCHIVE_SHA256)


def archive_specs(scope):
    if scope in ('x64', 'all'):
        layout = 'x64-whole-layout-v1'
        yield ([EVIDENCE / layout / 'tables.tar.gz'],
               'bfc64077c2b652caa5c8930d49adb12b8ebe04ef21adf82a920833a2e5ad87c7',
               {layout: layout})
    if scope == 'x64':
        return
    # The arithmetic diagnostic authenticates the actual v2 compiler receipt
    # and selects the prepared sources and object digests from that command.
    core = 'hol-linux-core-build-v3'
    yield ([EVIDENCE / 'hol-core-v3-actual.tar.gz'],
           'dd0eac0162118b59236776740325d827a6571d1a66f3c04676de9dcfbabc7207',
           {core: core})
    trial = 'hol-linux-knot-65-110-v2'
    yield ([EVIDENCE / trial / 'build.tar.gz'],
           '8fa6bc322b35098ef365eeafbbf7edf50ffb5b110a1b8e7823ec252541249de3',
           {trial: trial})
    if scope == 'trials':
        return
    for component in ('foundation', 'base32', 'base64', 'checker5', 'table21',
                      'relational11', 'checked-parts4', 'checked-parts56'):
        name = f'hol-{component}-v1-actual'
        manifest = json.loads((EVIDENCE / (name + '-archive.json')).read_bytes())
        directory = f'hol-linux-{component}-v1'
        yield ([EVIDENCE / (name + '.tar.gz')], manifest['archive_sha256'],
               {directory: directory})
    yield ([EVIDENCE / 'hol-static32-actual-preservation-v1/whole-static32-generation.tar.gz'],
           '1478405ab93a7b298f313d3ad22824f45428c67ce2d7c1dd3817e1a5a5b83093',
           {'generation/build': 'hol-linux-static32-v1'})
    parts = EVIDENCE / 'hol-remaining100-success-portable-parts-v1'
    yield ([parts / f'whole-successful-producer-and-auditor.tar.gz.part-{i:03d}' for i in range(3)],
           'd15b190d7c044fce204a8f98098e54c5a2d188a3f89912294ac73a829f993308',
           {'producer-build': 'hol-linux-remaining100-v3',
            'producer-evidence': 'hol-linux-remaining100-evidence-v3'})
    for stage in ('hol-linux-stage2-single-v5', 'hol-linux-stage3-single-v1'):
        directory = EVIDENCE / stage
        digest, filename = (directory / 'build.tar.gz.sha256').read_text().split()
        if filename != f'verification/cloud/evidence/{stage}/build.tar.gz':
            raise ValueError(f'wrong archive name for {stage}')
        yield [directory / 'build.tar.gz'], digest, {stage: stage}


def files(blob, roots):
    """Map only the selected member prefixes to fixed output directories."""
    seen = set()
    found = set()
    with tarfile.open(fileobj=io.BytesIO(blob), mode='r:gz') as archive:
        for member in archive:
            if member.isdir():
                continue
            path = PurePosixPath(member.name)
            if path.is_absolute() or '..' in path.parts:
                raise ValueError(f'unsafe archive name {member.name}')
            for prefix, dest in roots.items():
                if path.is_relative_to(prefix):
                    tail = path.relative_to(prefix)
                    key = PurePosixPath(dest) / tail
                    if not tail.parts or not member.isreg() or key in seen:
                        raise ValueError(f'unsafe or repeated member {member.name}')
                    seen.add(key)
                    found.add(prefix)
                    yield key, archive.extractfile(member).read()
                    break
    if found != set(roots):
        raise ValueError(f'missing archive roots {set(roots) - found}')


def restore(root, paths, digest, roots):
    blob = b''.join(path.read_bytes() for path in paths)
    if hashlib.sha256(blob).hexdigest() != digest:
        raise ValueError(f'archive digest mismatch for {paths[0]}')
    count = 0
    if root.is_symlink():
        raise ValueError(f'cannot restore through symlink {root}')
    root.mkdir(exist_ok=True)
    for key, data in files(blob, roots):
        path = root
        for directory in key.parts[:-1]:
            path = path / directory
            if path.is_symlink():
                raise ValueError(f'cannot restore through symlink {path}')
            path.mkdir(exist_ok=True)
        path = path / key.name
        if path.is_symlink() or (path.exists() and not path.is_file()):
            raise ValueError(f'unsafe destination {path}')
        if not path.exists():
            with path.open('xb') as out:
                out.write(data)
        if path.read_bytes() != data:
            raise ValueError(f'preserving conflicting file {path}')
        count += 1
    return dict(sha256=digest, files=count, directories=sorted(roots.values()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('scope', choices=('trials', 'hol', 'x64', 'all'))
    args = parser.parse_args()
    source = hol_source(ROOT) if args.scope in ('hol', 'all') else None
    rows = []
    for paths, digest, roots in archive_specs(args.scope):
        rows.append(restore(ROOT, paths, digest, roots))
    print(json.dumps(dict(restored=rows, hol_source=source, proof_acceptance=False, full_port_complete=False),
                     sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
