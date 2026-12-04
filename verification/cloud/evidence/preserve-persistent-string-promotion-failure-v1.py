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
BUILD = Path('/workspace/.proof-native/linux-persistent-string-promotion-v1')
OUTER = CLOUD / 'evidence/persistent-string-promotion-actual-launch-v1'
DEST = CLOUD / 'evidence/persistent-string-promotion-failure-v1'
FAILED = BUILD / 'evidence/20261204T085131-2a7c1da7c8c641dab56c12cbe07a0275/receipt.json'
SOURCE = ROOT / 'rocq/AguaLArenaNameLiveSliceFrame.v'
PINS = {
    BUILD / 'partial-extension-result.json': '62eb7a6657ea99b34a2320115f39458b115cce62753fc010da67ab4ca5e5e1a1',
    BUILD / 'request.json': '507439305e12d7daffc10627d5e8971fd2bbef8edd0a15861c3bdd7924b77556',
    FAILED: 'a566042318563cb4cac2a0fbe46e39fde2b90a46a438386ae0d6c7b04a30ba03',
    SOURCE: 'bccf4d56c8ac60dd1d999ee49ec982baf29b27998cc66a7008d47a109c21dc94',
    OUTER / 'outer-session-collection.json': '3fc4027fafa0f35dd5b3d99981e6e0e3a87ef283b3e92a6e61cdaff28415258d',
    OUTER / 'outer-outcome.json': '8b49d2e2a925666a44bf70dc67bbc8a83704d311691c950b6ac0203aa66ba94d',
    OUTER / 'failed-all-groups-absence.json': '091d50ee6355b9e1b39d012b5c07dfc15c501837591973004c198572815ba374',
    Path('/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v1.log'): '361ad11e3eb63320c93c3372e5833c0853a68798374780d4fa01f482afddae2c',
    CLOUD / 'persistent-string-promotion-root-launcher-selection-v3.json': 'd586bbc2010345fd3121179fe4f634e5241b3ade2aed109f0279a355a665a32e',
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
    need(not absence['members'] and not absence['errors'] and len(absence['leaders']) == 37, 'groups not absent')
    need('Cannot infer the implicit parameter k of encode' in (FAILED.parent / 'command.log').read_text(),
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
    need(len(markers) == 611 and sum(x['status'] == 'compiled' for x in markers) == 34 and
         sum(x['status'] == 'reused_partial_certificate' for x in markers) == 577, 'marker boundary differs')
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
    report = {'schema': 'persistent_string_promotion_failed_generation_preservation_v1',
        'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'status': 'failed_generation_bytes_metadata_and_complete_archive_readback_preserved_before_repair',
        'archive': {'path': str(archive), 'sha256': archive_sha, 'bytes': archive.stat().st_size},
        'inventory_before_sha256': sha(DEST / 'inventory-before.json'),
        'inventory_after_sha256': sha(DEST / 'inventory-after.json'),
        'pins': {str(p): h for p, h in PINS.items()}, 'members': len(seen),
        'single_gzip_envelope_crc_size_eof_checked': True, 'tar_end_zero_padding_bytes': padding,
        'outer_session': 58410, 'outer_exit_code': 1, 'successful_markers': 611,
        'original_partial_reuse': 577, 'fresh_compiles': 34,
        'failure': 'compile612 AguaLArenaNameLiveSliceFrame.v:241 cannot infer encode handle kind',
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
