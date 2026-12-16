#!/usr/bin/env python3
"""Publish verified compiler batches in pieces small enough for GitHub.

The pinned writer validates the actual compiler receipts and archive members.
Only its finished archive is partitioned. The manifest retains the whole hash.
"""
import argparse
import hashlib
import os
import json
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


def completed(order, raw):
    """Only consume full driver lines. The writer checks receipts independently."""
    end = 0
    for line in raw.splitlines(keepends=True):
        if not line.endswith('\n'):
            break
        if end == len(order):
            break
        prefix = f'{end + 1}/{len(order)} {order[end]}: '
        if not line.startswith(prefix):
            return end, True
        kind = line[len(prefix):-1]
        if kind not in ('compiled', 'reused_successful_linux_compile'):
            return end, True
        end += 1
    return end, end == len(order)


def boundary(build, dest, order):
    """Continue at the next inclusive index, rejecting foreign or gapped history."""
    plan = sha(build / 'source-plan.json')
    end = 0
    for path in sorted(dest.glob('compiled-*.json')):
        record = json.loads(path.read_bytes())
        start, last = record['start'], record['end']
        check(type(start) is int and type(last) is int and start == end+1 <= last <= len(order)
              and path.stem == f'compiled-{start:04d}-{last:04d}'
              and record['build'] == str(build.resolve()) and record['last'] == order[last-1]
              and record['file'] == path.stem + '.tar.gz' and record['plan_sha256'] == plan
              and all(record[k] is False for k in ('recursive_kernel_checked',
                                                    'full_port_complete', 'proof_acceptance')),
              'wrong or discontinuous batch')
        end = last
    return end


def follow(build, dest, size, seconds=30):
    """Stop at a failure, a terminal result, or the end of the plan."""
    import time
    check(size > 0 and seconds > 0, 'invalid checkpoint interval')
    order = json.loads((build / 'coqdep.json').read_bytes())['order']
    check(order and len(set(order)) == len(order), 'invalid dependency order')
    end = boundary(build, dest, order)
    while end < len(order):
        terminal = (build / 'result.json').is_file()
        limit, stop = completed(order, (dest / 'driver.log').read_text())
        check(limit >= end, 'driver history shorter than checkpoint history')
        while limit >= end + size or ((terminal or stop) and end < limit):
            last = min(end + size, limit)
            save(build, end + 1, last, dest)
            end = last
        if terminal or stop:
            break
        time.sleep(seconds)
    print('Archived through', end, 'of', len(order), 'in coqdep order')
    return end


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build', type=Path)
    parser.add_argument('start', type=int, nargs='?')
    parser.add_argument('end', type=int, nargs='?')
    parser.add_argument('destination', type=Path)
    parser.add_argument('--follow', type=int, metavar='SIZE',
                        help='save completed batches of SIZE modules from driver.log')
    args = parser.parse_args()
    if args.follow is None:
        if args.start is None or args.end is None:
            parser.error('provide both start and end, or use --follow SIZE')
        save(args.build, args.start, args.end, args.destination)
    else:
        if args.start is not None or args.end is not None:
            parser.error('omit start and end when following')
        follow(args.build, args.destination, args.follow)
