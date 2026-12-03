#!/usr/bin/env python3
"""Reproduce the exact official fpath0.7.3 archive; verify original opam hashes.

The original erratique download is network-blocked in the initial Cloud policy.
This uses the maintainer's exact GitHub tag source and the historical topkg
reproducible-distribution encoding. Nothing is installed unless BOTH original
opam checksums match. No opam metadata or expected checksum is changed.
"""
import argparse
import bz2
import datetime
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import tarfile
import tempfile

TAG_URL = 'https://codeload.github.com/dbuenzli/fpath/tar.gz/refs/tags/v0.7.3'
TAG_SHA256 = 'a61b508d847a15985a4aea6f80e36321506567deba482b8556dcd791865fc3ba'
TAG_COMMIT = '058ee28c067671e89bae819a6caf079add899812'
EXPECTED = {'sha256': '12b08ff192d037d9b6d69e9ca19d1d385184f20b3237c27231e437ac81ace70f',
            'md5': '0740b530e8fed5b0adc5eee8463cfc2f'}
MTIME = 1599552858
EXCLUDE = {'.git', '.gitignore', '.gitattributes', '.hg', '.hgignore', 'build',
           'Makefile', '_build', '.merlin', '.ocp-indent'}


def digest(data, algorithm='sha256'):
    return hashlib.new(algorithm, data).hexdigest()


def reproduce(path):
    if digest(path.read_bytes()) != TAG_SHA256:
        raise ValueError('source tag archive digest mismatch')
    files = {}
    with tarfile.open(path) as archive:
        for member in archive:
            if member.name.rstrip('/') == 'fpath-0.7.3' and member.isdir():
                continue
            if not member.name.startswith('fpath-0.7.3/'):
                raise ValueError('unexpected source archive prefix')
            name = member.name[len('fpath-0.7.3/'):].rstrip('/')
            if not name:
                continue
            if name in files or '..' in PurePosixPath(name).parts or PurePosixPath(name).is_absolute():
                raise ValueError('invalid or duplicate source path')
            if not (member.isfile() or member.isdir()) or member.mtime != MTIME:
                raise ValueError('unsupported source member metadata')
            data = archive.extractfile(member).read() if member.isfile() else b''
            files[name] = (member, data)
    # Exact topkg Readme -> opam description extraction for this pinned source.
    readme = files['README.md'][1].decode().splitlines()
    lines = readme[2:readme.index('## Installation')]
    while lines and not lines[-1]:
        lines.pop()
    lines = [s for s in lines if not s.startswith(('Home page:', 'Homepage:', 'Contact:', '%%VERSION'))]
    description = '\n'.join(lines)
    opam_adds = 'synopsis: """File system paths for OCaml"""\ndescription: """\\\n' + description + '"""\n'
    watermarks = {'NAME': 'fpath', 'VERSION': 'v0.7.3', 'VERSION_NUM': '0.7.3',
                  'PKG_HOMEPAGE': 'https://erratique.ch/software/fpath'}
    chunks = []
    for name, (member, data) in sorted(files.items()):
        if name in EXCLUDE:
            continue
        for key, value in watermarks.items():
            data = data.replace(('%%' + key + '%%').encode(), value.encode())
        if name == 'opam':
            data = ('version: "0.7.3"\n' + opam_adds).encode() + data
        filename = ('fpath-0.7.3/' + name).encode()
        if len(filename) > 100:
            raise ValueError('unexpected long source filename')
        header = bytearray(512)
        header[:len(filename)] = filename
        def octal(offset, length, value):
            encoded = f'{value:0{length - 1}o}'.encode()
            if len(encoded) != length - 1:
                raise ValueError('ustar field overflow')
            header[offset:offset + length - 1] = encoded
        octal(100, 8, 0o775 if member.isdir() or member.mode & 0o100 else 0o664)
        octal(108, 8, 0)
        octal(116, 8, 0)
        octal(124, 12, len(data))
        octal(136, 12, MTIME)
        header[148:156] = b'        '
        header[156:157] = b'5' if member.isdir() else b'0'
        header[257:262] = b'ustar'
        header[263:265] = b'00'
        # Historical topkg writes devmajor and devminor at the SAME offset.
        # Matching the trusted original bytes requires preserving this encoding.
        octal(329, 8, 0)
        octal(148, 9, sum(header))
        chunks += [header, data, bytes((-len(data)) % 512)]
    return bz2.compress(b''.join(chunks) + bytes(1024), compresslevel=9)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proof-root', type=Path, required=True)
    parser.add_argument('--source-archive', type=Path)
    parser.add_argument('--cache', action='store_true', help='Insert ONLY checksum-matching bytes into the opam download cache')
    args = parser.parse_args()
    root = args.proof_root.resolve()
    evidence = root / 'cloud-bootstrap'
    evidence.mkdir(parents=True, exist_ok=True)
    run = Path(tempfile.mkdtemp(prefix='fpath-recovery-', dir=evidence))
    record = {'created_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
              'scope': 'exact dependency archive reconstruction; no proof acceptance',
              'full_port_complete': False, 'source_url': TAG_URL, 'source_commit': TAG_COMMIT,
              'source_archive_sha256': TAG_SHA256, 'expected_original_checksums': EXPECTED,
              'helper_sha256': digest(Path(__file__).read_bytes()), 'state': 'not_completed'}
    try:
        metadata = root / 'opam-repository/packages/fpath/fpath.0.7.3/opam'
        metadata_text = metadata.read_text()
        declared = dict(re.findall(r'"(sha256|md5)=([0-9a-f]+)"', metadata_text))
        if declared != EXPECTED:
            raise ValueError('pinned opam metadata checksums differ from exact expected original checksums')
        record['opam_metadata_sha256'] = digest(metadata.read_bytes())
        source = args.source_archive or run / 'fpath-v0.7.3-source.tar.gz'
        if args.source_archive is None:
            subprocess.run(['curl', '--fail', '--location', '--max-time', '60', TAG_URL,
                            '-o', str(source)], check=True)
        record['source_path'] = str(source.resolve())
        artifact = reproduce(source)
        actual = {algorithm: digest(artifact, algorithm) for algorithm in EXPECTED}
        record['actual_checksums'] = actual
        record['bytes'] = len(artifact)
        (run / 'candidate.tbz').write_bytes(artifact)
        if actual != EXPECTED:
            raise ValueError('reconstruction is NOT the original archive; refusing cache insertion')
        record['state'] = 'exact_original_archive_reconstructed'
        if args.cache:
            for algorithm, expected in EXPECTED.items():
                destination = root / 'opam/download-cache' / algorithm / expected[:2] / expected
                destination.parent.mkdir(parents=True, exist_ok=True)
                if destination.exists():
                    if destination.read_bytes() != artifact:
                        raise ValueError('existing cache file conflicts; preserving it')
                else:
                    with destination.open('xb') as stream:
                        stream.write(artifact)
            record['state'] = 'exact_original_archive_verified_and_cached'
    except Exception as exc:
        record['failure'] = f'{type(exc).__name__}: {exc}'
        raise
    finally:
        (run / 'receipt.json').write_text(json.dumps(record, indent=2, sort_keys=True) + '\n')
        print(run / 'receipt.json')


if __name__ == '__main__':
    main()
