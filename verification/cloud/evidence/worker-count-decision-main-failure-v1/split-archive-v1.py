#!/usr/bin/env python3
"""Add hash-bound <=64 MiB transport parts; never alter the original archive."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import stat

BASE = Path(__file__).resolve().parent
ORIGINAL = BASE / 'whole-failed-generation.tar.gz'
EXPECTED = 'b8d4cc78325b2f375dfc9fd94f491fdf2559fcae33c61cffc76046e690968e1c'
DESTINATION = BASE / 'archive-parts-v1'
LIMIT = 64 * 1024 ** 2

def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def identity(path):
    row = path.lstat()
    assert stat.S_ISREG(row.st_mode) and row.st_nlink == 1
    return {key: getattr(row, key) for key in ('st_dev', 'st_ino', 'st_mode', 'st_nlink', 'st_uid',
                                              'st_gid', 'st_size', 'st_mtime_ns', 'st_ctime_ns')}

before = identity(ORIGINAL)
assert before['st_size'] == 290140226 and digest(ORIGINAL) == EXPECTED
manifest_path = BASE / 'archive-manifest.json'
assert digest(manifest_path) == '9568538503f506ae93d26401756d30fd37c6ef820fbb88d435453cd235748957'
DESTINATION.mkdir(exist_ok=False)
parts, position = [], 0
written_hash = hashlib.sha256()
with ORIGINAL.open('rb') as source:
    while position < before['st_size']:
        index = len(parts)
        path = DESTINATION / ('part-%03d.bin' % index)
        size = min(LIMIT, before['st_size'] - position)
        remaining, part_hash = size, hashlib.sha256()
        with path.open('xb') as output:
            while remaining:
                block = source.read(min(1024 ** 2, remaining))
                assert block, 'original archive truncated while splitting'
                output.write(block); written_hash.update(block); part_hash.update(block)
                remaining -= len(block)
            output.flush(); os.fsync(output.fileno())
        path.chmod(0o444)
        parts.append({'index': index, 'path': str(path), 'offset': position, 'bytes': size,
                      'sha256': part_hash.hexdigest()})
        position += size
    assert source.read(1) == b''
assert written_hash.hexdigest() == EXPECTED
assert {p.name for p in DESTINATION.iterdir()} == {Path(row['path']).name for row in parts}
readback_hash = hashlib.sha256()
readback_bytes = 0
for row in parts:
    path = Path(row['path'])
    assert path.stat().st_size == row['bytes'] <= LIMIT
    current = hashlib.sha256()
    with path.open('rb') as stream:
        while block := stream.read(1024 ** 2):
            readback_hash.update(block); current.update(block); readback_bytes += len(block)
    assert current.hexdigest() == row['sha256']
assert readback_hash.hexdigest() == EXPECTED and readback_bytes == before['st_size']
assert identity(ORIGINAL) == before and digest(ORIGINAL) == EXPECTED
ignore = BASE / '.gitignore'
with ignore.open('x') as stream:
    stream.write('/whole-failed-generation.tar.gz\n')
    stream.flush(); os.fsync(stream.fileno())
ignore.chmod(0o444)
record = {'schema': 'whole_failed_main_generation_transport_parts_v1',
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status': 'all_parts_stream_readback_concatenation_equals_original_archive',
    'original_archive': {'path': str(ORIGINAL), 'sha256': EXPECTED, 'bytes': before['st_size'],
                         'identity_before_and_after': before},
    'original_preservation_manifest': {'path': str(manifest_path), 'sha256': digest(manifest_path)},
    'maximum_part_bytes': LIMIT, 'part_count': len(parts), 'parts_in_concatenation_order': parts,
    'concatenation_sha256': readback_hash.hexdigest(), 'concatenation_bytes': readback_bytes,
    'gitignore': {'path': str(ignore), 'sha256': digest(ignore), 'exact_content': '/whole-failed-generation.tar.gz\n'},
    'splitter_source': {'path': str(Path(__file__).resolve()), 'sha256': digest(Path(__file__).resolve())},
    'original_archive_bytes_and_identity_unchanged': True, 'existing_metadata_rewritten': False,
    'compiler_or_kernel_executed': False, 'proof_lock_acquired': False, 'certificate_issued': False,
    'proof_acceptance': False, 'full_port_complete': False,
    'reconstruction': 'Concatenate the listed part files in ascending index order without inserted bytes. Check the resulting SHA256 against original_archive.sha256 before reading the PAX gzip tar.'}
target = DESTINATION / 'split-manifest.json'
with target.open('x') as stream:
    stream.write(json.dumps(record, indent=2, sort_keys=True) + '\n')
    stream.flush(); os.fsync(stream.fileno())
target.chmod(0o444)
print(json.dumps({'manifest': str(target), 'manifest_sha256': digest(target), 'parts': len(parts),
                  'bytes': readback_bytes, 'concatenation_sha256': readback_hash.hexdigest()}))
