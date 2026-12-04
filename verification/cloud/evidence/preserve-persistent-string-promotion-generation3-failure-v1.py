#!/usr/bin/env python3
"""One-off readonly preservation of the exact failed 694 generation before repair.

Byte/metadata preservation only; no proof or origin acceptance. No subprocesses.
"""
import datetime
import decimal
import gzip
import hashlib
import json
import os
from pathlib import Path
import stat
import tarfile
import zlib

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
BUILD = Path('/workspace/.proof-native/linux-persistent-string-promotion-v3')
OUTER = CLOUD / 'evidence/persistent-string-promotion-actual-launch-v3'
DEST = CLOUD / 'evidence/persistent-string-promotion-failure-v3'
FAILED = BUILD / 'evidence/20261204T104506-7e6bf1ca60aa4cd9bb6526458e3b4e3e/receipt.json'
SOURCE = ROOT / 'rocq/AguaLArenaTypedNamePersistentOps.v'
PINS = {
    Path('/workspace/.proof-native/linux-persistent-string-promotion-v3/partial-extension-result.json'): '45ba90d911710defa0b8ade80f61721e1361e2b9a7d93c0e61e5e56465d6a791',
    Path('/workspace/.proof-native/linux-persistent-string-promotion-v3/request.json'): '592984bd8831e0002d00699b3229ab5dbd67dd9ed8baa8dd2d4bbf86b1704910',
    Path('/workspace/.proof-native/linux-persistent-string-promotion-v3/evidence/20261204T104506-7e6bf1ca60aa4cd9bb6526458e3b4e3e/receipt.json'): 'd8e84528fab6ed563cd116f39dea29d6c1c6eafeb6522534fb520e0f05e4e387',
    Path('/workspace/conleche-to-hol-rocq/rocq/AguaLArenaTypedNamePersistentOps.v'): '805e7aaf0b864bbbebafe7e19dac2c90dfbd36c84af9e524b2be1891e8f785a9',
    Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-actual-launch-v3/outer-session-collection.json'): '430d6ad4b8b1619ac0617e462096815824b95c76542897bc24ead0c525fabddb',
    Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-actual-launch-v3/outer-outcome.json'): 'acf0ada1c3200790bc31dad763732cf40265686904573ade22d6eaf27319607c',
    Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-actual-launch-v3/failed-all-groups-absence.json'): 'ee0a0454c89ba116ca992e0b365e80ae753cce592af0b6041e78d3b9fd2dc539',
    Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-actual-launch-v3/post-terminal-all-serial-groups-absence.json'): 'ca92b098c7fcab206c2911fe470943862b99aef058b16a7c67dcf6cae877598b',
    Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-actual-launch-v3/root-failure-observation.json'): '4433a2905057d6552bb83424f708877c99afd54c6e7b2a65f93e640202d7203c',
    Path('/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v3.log'): 'f3f69721885d41c421b816d9760a2361ec86b99affc52063d0edd4659e6aa907',
    Path('/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-launcher-root-source-review-v5.json'): '791cc88ea8621622a328d37307dfc36cd4cf8f355e4969d2a070746ee382425b',
    Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-root-activation-v3/one-shot-gate.json'): 'eaed5e02752b24b8517f8d6df011779e9596613b1cf3170b46476593262b0ac0',
    Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-root-activation-v3/root-activation-record.json'): '04403bae1226d09b809eaf3240910e1092aadca378e194f29968ed02e86ada10',
    Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-v3-session-start.json'): 'a8eae618a7614700cd8c820a6d28444bcf51928d617184004a50736170d2b4fd',
}


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def save(path, value):
    with path.open('x') as stream:
        json.dump(value, stream, indent=2, sort_keys=True, allow_nan=False)
        stream.write('\n')
        stream.flush()
        os.fsync(stream.fileno())


def row(path):
    need(path.is_absolute() and path.resolve(strict=True) == path, 'noncanonical input')
    s = path.lstat()
    kind = 'file' if stat.S_ISREG(s.st_mode) else 'directory' if stat.S_ISDIR(s.st_mode) else None
    need(kind is not None and (kind != 'file' or s.st_nlink == 1), 'special/aliased input')
    need(path.suffix != '.env', 'environment files excluded')
    answer = {'path': str(path), 'kind': kind, **{k: getattr(s, 'st_' + k) for k in
        ('mode', 'uid', 'gid', 'dev', 'ino', 'nlink', 'size', 'mtime_ns', 'ctime_ns')}}
    if kind == 'file':
        answer['sha256'] = sha(path)
    end = path.lstat()
    need(all(getattr(end, 'st_' + k) == answer[k] for k in
         ('mode', 'uid', 'gid', 'dev', 'ino', 'nlink', 'size', 'mtime_ns', 'ctime_ns')),
         'input changed during hash')
    return answer


def inventory(controls):
    paths = {'generation': BUILD}
    for path in sorted(BUILD.rglob('*')):
        paths['generation/' + str(path.relative_to(BUILD))] = path
    for path in sorted(controls):
        if not path.is_relative_to(BUILD):
            paths['controls/' + str(path).lstrip('/')] = path
    return {name: row(path) for name, path in paths.items()}


def complete_gzip(path):
    decoder = zlib.decompressobj(31)
    total, tail = 0, b''
    with path.open('rb') as stream:
        while block := stream.read(65536):
            need(not decoder.eof, 'extra compressed member or trailing bytes')
            data = decoder.decompress(block)
            need(not decoder.unused_data and not decoder.unconsumed_tail, 'extra gzip payload')
            need(len(data) <= 68 * 1024**2, 'decompression block bound')
            total += len(data)
            tail = (tail + data)[-20480:]
    need(decoder.eof and decoder.flush() == b'', 'incomplete gzip envelope')
    return total, tail


def main():
    for path, expected in PINS.items():
        need(sha(path) == expected, 'pinned failure changed: ' + str(path))
    need(sha(BUILD / SOURCE.name) == PINS[SOURCE], 'staged/current source differs')
    result, receipt = read(BUILD / 'partial-extension-result.json'), read(FAILED)
    collection, outcome = read(OUTER / 'outer-session-collection.json'), read(OUTER / 'outer-outcome.json')
    need(type(collection['tool_result']['exit_code']) is int and collection['tool_result']['exit_code'] == 1,
         'outer exit not collected')
    need(json.loads(collection['tool_result']['output']) == outcome and outcome['outer_exit_code'] == 1,
         'outer outcome mismatch')
    need(result['status'] == 'not_passed' and receipt['status'] == 'command_failed' and receipt['exit_code'] == 1,
         'wrong terminal generation')
    absence = read(OUTER / 'failed-all-groups-absence.json')
    need(not absence['members'] and not absence['errors'] and not absence['disappeared'] and len(absence['leaders']) == 40, 'groups not absent')
    need('Found no subterm matching' in (FAILED.parent / 'command.log').read_text(),
         'unexpected source failure')
    controls = set(PINS) | set(OUTER.glob('*.json')) | {Path(__file__).absolute()}
    for item in result['commands']:
        path = Path(item['receipt'])
        need(sha(path) == item['receipt_sha256'], 'receipt changed')
        command = read(path)
        for name, expected in command['inputs'].items():
            target = Path(name)
            need(sha(target) == expected, 'command input changed')
            controls.add(target)
        for name, expected in command['evidence_files'].items():
            need(sha(path.parent / name) == expected, 'raw evidence changed')
    markers = [read(p) for p in (BUILD / 'compiled').glob('*.json')]
    need(len(markers) == 614 and sum(x['kind'] == 'compiled' for x in markers) == 37 and
         sum(x['kind'] == 'reused_partial_certificate' for x in markers) == 577, 'marker boundary differs')
    before = inventory(controls)
    need(not DEST.exists() and not DEST.is_symlink() and DEST.parent.resolve() == DEST.parent, 'destination not fresh')
    DEST.mkdir()
    save(DEST / 'inventory-before.json', before)
    archive = DEST / 'whole-failed-generation.tar.gz'
    with archive.open('xb') as stream:
        with gzip.GzipFile(filename='', fileobj=stream, mode='wb', mtime=0, compresslevel=1) as zipped:
            with tarfile.open(fileobj=zipped, mode='w|', format=tarfile.PAX_FORMAT) as tar:
                for name, expected in before.items():
                    path = Path(expected['path'])
                    need(row(path) == expected, 'input changed before archive')
                    info = tar.gettarinfo(str(path), arcname=name)
                    info.pax_headers['mtime'] = str(decimal.Decimal(expected['mtime_ns']) / decimal.Decimal(10**9))
                    if expected['kind'] == 'file':
                        with path.open('rb') as data:
                            tar.addfile(info, data)
                    else:
                        tar.addfile(info)
        stream.flush()
        os.fsync(stream.fileno())
    archive_sha = sha(archive)
    seen, last_end = set(), 0
    with tarfile.open(archive, 'r:gz') as tar:
        for member in tar:
            name = member.name.rstrip('/')
            need(name in before and name not in seen, 'unexpected or duplicate archive member')
            seen.add(name)
            expected = before[name]
            need((member.mode, member.uid, member.gid) ==
                 (stat.S_IMODE(expected['mode']), expected['uid'], expected['gid']), 'archive metadata changed')
            need(decimal.Decimal(member.pax_headers['mtime']) * 10**9 == expected['mtime_ns'], 'archive mtime changed')
            if expected['kind'] == 'file':
                need(member.isfile() and member.size == expected['size'], 'archive file differs')
                with tar.extractfile(member) as stream:
                    need(hashlib.file_digest(stream, 'sha256').hexdigest() == expected['sha256'], 'archive bytes differ')
            else:
                need(member.isdir() and member.size == 0, 'archive directory differs')
            last_end = member.offset_data + ((member.size + 511) // 512) * 512
    need(seen == set(before), 'incomplete archive membership')
    total, tail = complete_gzip(archive)
    padding = total - last_end
    need(1024 <= padding <= 11264 and total % 10240 == 0 and padding <= len(tail) and
         tail[-padding:] == bytes(padding), 'tar end blocks or zero padding differ')
    after = inventory(controls)
    need(after == before and sha(archive) == archive_sha, 'preservation inputs/archive changed')
    save(DEST / 'inventory-after.json', after)
    report = {'schema': 'persistent_string_promotion_failed_generation_preservation_v3',
        'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'status': 'failed_generation_bytes_metadata_and_complete_archive_readback_preserved_before_repair',
        'archive': {'path': str(archive), 'sha256': archive_sha, 'bytes': archive.stat().st_size},
        'inventory_before_sha256': sha(DEST / 'inventory-before.json'),
        'inventory_after_sha256': sha(DEST / 'inventory-after.json'),
        'pins': {str(p): h for p, h in PINS.items()}, 'members': len(seen),
        'single_gzip_envelope_crc_size_eof_checked': True, 'tar_end_zero_padding_bytes': padding,
        'outer_session': 27377, 'outer_exit_code': 1, 'successful_markers': 614,
        'original_partial_reuse': 577, 'fresh_compiles': 37,
        'failure': 'compile615 AguaLArenaTypedNamePersistentOps.v:60 cannot rewrite named persistent fresh handle',
        'source_before_sha256': PINS[SOURCE], 'originals_unchanged': True,
        'whole_generation_preserved': True, 'kernel_executed': False,
        'usable_as_origin': False, 'proof_acceptance': False, 'full_port_complete': False,
        'scope': 'Readonly failed-generation preservation. No successful proof or audit; source repair may follow.'}
    save(DEST / 'archive-manifest.json', report)
    need(inventory(controls) == before and sha(archive) == archive_sha, 'final preservation anchors changed')
    print(json.dumps({'manifest': str(DEST / 'archive-manifest.json'),
        'manifest_sha256': sha(DEST / 'archive-manifest.json'), 'archive': report['archive'], 'members': len(seen)}))


if __name__ == '__main__':
    main()
