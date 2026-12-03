#!/usr/bin/env python3
"""Cache byte-identical Debian mirrors of pinned opam dependency archives.

This changes no opam metadata or checksums. Every advertised SHA256/SHA512
checksum in the pinned package's url block must match before cache insertion.
"""
import argparse
import datetime
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proof-root', required=True, type=Path)
    args = parser.parse_args()
    root = args.proof_root.resolve()
    packages = root / 'opam-repository/packages'
    cache = root / 'opam/download-cache'
    run = Path(tempfile.mkdtemp(prefix='dependency-mirrors-', dir=root / 'cloud-bootstrap'))
    records = []
    try:
        for name, version in (
            ('fmt', '0.11.0'), ('bos', '0.2.1'), ('astring', '0.8.5'),
            ('rresult', '0.7.0'), ('logs', '0.10.0'), ('topkg', '1.1.1'),
            ('jsonm', '1.0.2'), ('uutf', '1.0.4'),
        ):
            metadata = packages / name / f'{name}.{version}' / 'opam'
            source = metadata.read_text()
            block = source[source.index('url {'):]
            hashes = re.findall(r'"(sha256|sha512)=([0-9a-f]+)"', block)
            if not hashes:
                raise RuntimeError(f'No trusted checksums in {metadata}')
            paths = [cache / alg / digest[:2] / digest for alg, digest in hashes]
            if all(p.is_file() and hashlib.new(alg, p.read_bytes()).hexdigest() == digest
                   for p, (alg, digest) in zip(paths, hashes)):
                records.append({'package': f'{name}.{version}', 'state': 'verified_existing_cache',
                                'checksums': dict(hashes)})
                continue
            source_name = name if name in ('jsonm', 'uutf') else f'ocaml-{name}'
            url = (f'https://deb.debian.org/debian/pool/main/{source_name[0]}/{source_name}/'
                   f'{source_name}_{version}.orig.tar.bz2')
            downloaded = run / f'{name}-{version}.tar.bz2'
            subprocess.run(['curl', '--fail', '--location', '--retry', '3',
                            url, '-o', str(downloaded)], check=True)
            data = downloaded.read_bytes()
            for alg, digest in hashes:
                if hashlib.new(alg, data).hexdigest() != digest:
                    raise RuntimeError(f'Mirror mismatch: {url}')
            for path in paths:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(data)
            records.append({'package': f'{name}.{version}', 'state': 'verified_and_cached',
                            'mirror': url, 'checksums': dict(hashes),
                            'metadata_sha256': hashlib.sha256(metadata.read_bytes()).hexdigest()})
    finally:
        (run / 'receipt.json').write_text(json.dumps({
            'created_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
            'scope': 'dependency archive verification only; no project proof acceptance',
            'records': records,
        }, indent=2) + '\n')
        print(run / 'receipt.json')


if __name__ == '__main__':
    main()
