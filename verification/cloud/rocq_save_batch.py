#!/usr/bin/env python3
"""Publish verified compiler batches in pieces small enough for GitHub.

The pinned writer validates the actual compiler receipts and archive members.
Only its finished archive is partitioned. The manifest retains the whole hash.
"""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from restore_rocq_origins import check, sha

HERE = Path(__file__).resolve().parent
WRITER = HERE / 'evidence/agua-loaded-elf-driver-v4/archive_finished.py'
WRITER_SHA = 'f860b730f9cd6299481aad2c01a91d1292f7f89a70cf4dcd548f779c4d6324fb'
PART_BYTES = 40_000_000


def publish(archive, dest, expected, limit=PART_BYTES):
    """Write exclusively. Keep the original manifest as the publication marker."""
    check(limit > 0 and 0 < archive.stat().st_size <= limit * 1000, 'invalid archive size')
    split = archive.stat().st_size > limit
    check(not (dest / archive.name).exists() and not any(dest.glob(archive.name + '.part-*')),
          'batch already exists')
    parts = []
    with archive.open('rb') as src:
        while data := src.read(limit):
            name = archive.name + (f'.part-{len(parts):03d}' if split else '')
            target = dest / name
            with target.open('xb') as out:
                out.write(data)
            parts.append(target)
    digest = hashlib.sha256()
    for target in parts:
        digest.update(target.read_bytes())
    check(digest.hexdigest() == expected, 'reassembled compiler archive differs')
    return parts


def save(build, start, end, dest):
    import json
    check(sha(WRITER) == WRITER_SHA, 'unexpected writer')
    name = f'compiled-{start:04d}-{end:04d}'
    manifest = dest / (name + '.json')
    check(not manifest.exists(), 'batch manifest already exists')
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, PYTHONPATH=str(HERE))
        subprocess.run([sys.executable, '-P', '-B', str(WRITER), str(build),
                        str(start), str(end), tmp], env=env, check=True)
        raw = (Path(tmp) / manifest.name).read_bytes()
        metadata = json.loads(raw)
        archive = Path(tmp) / (name + '.tar.gz')
        check(metadata['file'] == archive.name and metadata['build'] == str(build.resolve())
              and (metadata['start'], metadata['end']) == (start, end), 'wrong archive')
        pieces = publish(archive, dest, metadata['sha256'])
        with manifest.open('xb') as out:
            out.write(raw)
        print('Published', len(pieces), 'file(s) for', manifest.name)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build', type=Path)
    parser.add_argument('start', type=int)
    parser.add_argument('end', type=int)
    parser.add_argument('destination', type=Path)
    args = parser.parse_args()
    save(args.build, args.start, args.end, args.destination)
