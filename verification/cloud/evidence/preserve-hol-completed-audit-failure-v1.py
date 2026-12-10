"""Bounded readonly preservation of failed completed-audit session 82422.

Source candidate only until independent/root review and fresh serial admission.
No subprocess, proof command, source repair, deletion, resume or origin acceptance.
Run only through the separately pinned linux_job recipe and shared proof lock.
"""
import base64
import contextlib
import datetime
import decimal
import gzip
import hashlib
import json
import math
import os
from pathlib import Path
import re
import stat
import sys
import tarfile
import zlib

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
OBS_DIR = CLOUD / 'evidence/hol-completed-audit-failed-observation-v1'
OBS = OBS_DIR / 'observation.json'
INV = OBS_DIR / 'inventory.json'
PLAN = CLOUD / 'evidence/hol-completed-audit-failure-preservation-source-v1/extra-controls.json'
DEST = CLOUD / 'evidence/hol-completed-audit-failure-preserved-v1'
WORKER = CLOUD / 'evidence/preserve-hol-completed-audit-failure-v1.py'
ROOTS = {
    'child-audit': str(CLOUD / 'evidence/hol-remaining100-completed-audit-actual-v2'),
    'job-evidence': '/workspace/.proof-native/hol-remaining100-completed-audit-jobs-v2',
    'outer': str(CLOUD / 'evidence/hol-remaining100-completed-audit-outer-v2'),
    'root-activation': str(CLOUD / 'evidence/hol-remaining100-completed-audit-activation-v2'),
}
BASE_PINS = {
    str(OBS): '4add016bf03cfc8b30bd0864ff3e45763800eddb1863fa50d27b18361a3aa921',
    str(INV): '79c63de0d86292bfcf0ac541b624179adf578ca742734ca98e23cf8fdf13760d',
    str(OBS_DIR / 'tool-collection.json'): '924b76a83360fbad8dd410b6f2aef9c36d6da10bd0f76f3fecb059fec448fb4c',
}
STAT_KEYS = ('mode', 'uid', 'gid', 'dev', 'ino', 'nlink', 'size', 'mtime_ns', 'ctime_ns')
HEX = re.compile('[0-9a-f]{64}\\Z', re.ASCII)
POLICY = {'rss_cap_bytes': 2 * 2**30, 'timeout_seconds': 180, 'reserve_bytes': 7 * 2**30,
          'sampling_seconds': 0.1, 'lock': '/workspace/.proof-linux/proof.lock'}


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def same(left, right):
    if type(left) is not type(right): return False
    if type(left) is dict: return left.keys() == right.keys() and all(same(left[k], right[k]) for k in left)
    if type(left) is list: return len(left) == len(right) and all(same(a, b) for a, b in zip(left, right))
    return left == right


def strict_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, 'duplicate JSON key')
            result[key] = value
        return result
    def constant(value): raise RuntimeError('nonfinite JSON constant')
    def floating(value):
        result = float(value); need(math.isfinite(result), 'nonfinite JSON number'); return result
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=constant, parse_float=floating)


def lexical(raw):
    need(type(raw) is str, 'path must be a string')
    path = Path(raw)
    need(path.is_absolute() and str(path) == raw and '..' not in path.parts, 'canonical lexical path')
    need(all(part != '.env' and not part.endswith('.env') for part in path.parts), 'environment paths excluded')
    return path


def ancestors(path):
    for parent in reversed(path.parents):
        info = parent.lstat()
        need(stat.S_ISDIR(info.st_mode) and not stat.S_ISLNK(info.st_mode)
             and parent.resolve(strict=True) == parent, 'real canonical ancestor required')


def stat_identity(info):
    return {key: getattr(info, 'st_' + key) for key in STAT_KEYS}


@contextlib.contextmanager
def opened(path, expected):
    ancestors(path)
    before = path.lstat()
    need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and path.resolve(strict=True) == path,
         'canonical single-link regular file required')
    need(same(stat_identity(before), {key: expected[key] for key in STAT_KEYS}), 'file metadata changed before open')
    with path.open('rb') as stream:
        need(same(stat_identity(os.fstat(stream.fileno())), stat_identity(before)), 'opened descriptor identity differs')
        yield stream
        need(same(stat_identity(os.fstat(stream.fileno())), stat_identity(before)), 'opened descriptor changed')
    need(same(stat_identity(path.lstat()), stat_identity(before)) and path.resolve(strict=True) == path,
         'file path changed during read')


def row(raw):
    path = lexical(raw); ancestors(path)
    info = path.lstat()
    kind = 'file' if stat.S_ISREG(info.st_mode) else 'directory' if stat.S_ISDIR(info.st_mode) else None
    need(kind is not None and path.resolve(strict=True) == path, 'special or aliased input')
    need(kind != 'file' or info.st_nlink == 1, 'hardlinked file excluded')
    result = {'path': str(path), 'kind': kind, **stat_identity(info)}
    if kind == 'file':
        with opened(path, result) as stream:
            result['sha256'] = hashlib.file_digest(stream, 'sha256').hexdigest()
    need(same(stat_identity(path.lstat()), stat_identity(info)), 'input changed during inventory')
    return result


def file_bytes(path, expected_sha):
    value = row(str(path)); need(value['kind'] == 'file' and value['sha256'] == expected_sha, 'pinned file differs')
    with opened(path, value) as stream: raw = stream.read()
    need(hashlib.sha256(raw).hexdigest() == expected_sha, 'pinned read bytes differ')
    return raw


def sha(path):
    return row(str(path))['sha256']


def save(path, value):
    with path.open('x') as stream:
        json.dump(value, stream, indent=2, sort_keys=True, allow_nan=False)
        stream.write('\n'); stream.flush(); os.fsync(stream.fileno())


def validate_inventory(value, observation):
    need(type(value) is dict and len(value) == 819, 'exact immutable 819 members required')
    need(type(observation) is dict and same(observation['roots'], ROOTS), 'exact four roots')
    need(type(observation['controls']) is list and len(observation['controls']) == len(set(observation['controls'])) == 795,
         'exact 794 declared controls plus observer')
    seen = set()
    for name, item in value.items():
        need(type(name) is str and type(item) is dict, 'inventory object')
        need(item.get('kind') in ('file', 'directory'), 'inventory kind')
        expected_keys = {'path', 'kind', *STAT_KEYS} | ({'sha256'} if item['kind'] == 'file' else set())
        need(set(item) == expected_keys, 'closed inventory row')
        path = lexical(item['path']); need(str(path) not in seen, 'duplicate original path'); seen.add(str(path))
        for key in STAT_KEYS: need(type(item[key]) is int and item[key] >= 0, 'integer metadata required')
        need((stat.S_ISREG(item['mode']) if item['kind'] == 'file' else stat.S_ISDIR(item['mode'])), 'mode/kind mismatch')
        if item['kind'] == 'file':
            need(item['nlink'] == 1 and type(item['sha256']) is str and HEX.fullmatch(item['sha256']), 'single-link pinned file')
        memberships = [(label, Path(root)) for label, root in ROOTS.items() if path.is_relative_to(root)]
        need(len(memberships) <= 1, 'overlapping roots')
        if memberships:
            label, root = memberships[0]
            expected_name = label if path == root else label + '/' + path.relative_to(root).as_posix()
        else:
            need(str(path) in observation['controls'] and item['kind'] == 'file', 'unlisted outside control')
            expected_name = 'controls/' + str(path).lstrip('/')
        need(name == expected_name, 'archive member name differs')
    need(set(observation['controls']) <= seen, 'omitted control')
    need(all(label in value and value[label]['kind'] == 'directory' and value[label]['path'] == root
             for label, root in ROOTS.items()), 'root directory omitted')
    need(sum(item['kind'] == 'file' for item in value.values()) == 814, 'exact file count')
    need(sum(item['size'] for item in value.values() if item['kind'] == 'file') == 584261704, 'exact byte count')
    for key, count in {'session_id': 82422, 'declared_input_count': 794, 'actual_command_count': 1,
                       'tool_exit_code': 1, 'accepted_HOL_replay_units_unchanged': 242,
                       'root_count': 4, 'member_count': 819, 'file_count': 814, 'file_bytes': 584261704}.items():
        need(type(observation[key]) is int and observation[key] == count, 'exact integer observation census')
    need(observation['auditor_reached'] is False and observation['original42729_terminal_still_lost'] is True
         and observation['new82422_terminal_collected'] is True, 'exact guard-failed collected generation')
    for key in ('whole_generation_preservation_complete', 'usable_as_origin', 'proof_acceptance', 'full_port_complete'):
        need(observation[key] is False, 'observation cannot confer acceptance')


def directory_children(expected):
    paths = {item['path'] for item in expected.values()}
    return {item['path']: sorted(p for p in paths if str(Path(p).parent) == item['path'])
            for item in expected.values() if item['kind'] == 'directory'}


def inventory(expected):
    # Enumerate only the five declared directories, compare names first, and
    # never open or recursively descend through an unlisted child.
    for parent, children in directory_children(expected).items():
        path = lexical(parent); ancestors(path)
        need(path.resolve(strict=True) == path and stat.S_ISDIR(path.lstat().st_mode), 'real input directory')
        need(sorted(str(p) for p in path.iterdir()) == children, 'original directory membership changed')
    return {name: row(item['path']) for name, item in expected.items()}


def validate_plan(plan):
    need(type(plan) is dict and set(plan) == {'schema', 'extra_controls', 'destination', 'policy',
         'execution_authorization', 'proof_acceptance', 'full_port_complete'}, 'closed source-control plan')
    need(plan['schema'] == 'hol_completed_audit_failure_preservation_controls_v1'
         and plan['destination'] == str(DEST) and same(plan['policy'], POLICY), 'fixed destination/policy')
    need(type(plan['extra_controls']) is dict and 4 <= len(plan['extra_controls']) <= 32, 'bounded extra source controls')
    for path, digest in plan['extra_controls'].items():
        need(lexical(path).is_relative_to(CLOUD) and path != str(PLAN), 'repository extra control; plan cannot hash itself')
        need(type(digest) is str and HEX.fullmatch(digest), 'control digest')
    need(all(plan['extra_controls'].get(path) == digest for path, digest in BASE_PINS.items()), 'base metadata controls missing')
    need(str(WORKER) in plan['extra_controls'], 'worker source must be preserved')
    need(all(plan[key] is False for key in ('execution_authorization', 'proof_acceptance', 'full_port_complete')),
         'source plan is not an activation')


def check_member(member, expected, payload_sha):
    need((member.mode, member.uid, member.gid) ==
         (stat.S_IMODE(expected['mode']), expected['uid'], expected['gid']), 'archive metadata changed')
    need(set(member.pax_headers) <= {'path', 'mtime'}, 'unexpected PAX metadata')
    need('mtime' in member.pax_headers and decimal.Decimal(member.pax_headers['mtime']) * 10**9 == expected['mtime_ns'],
         'archive mtime changed')
    need(not member.linkname, 'archive links forbidden')
    if expected['kind'] == 'file':
        need(member.isfile() and member.size == expected['size'] and payload_sha == expected['sha256'], 'archive file bytes differ')
    else:
        need(member.isdir() and member.size == 0 and payload_sha is None, 'archive directory differs')


def complete_gzip(path):
    decoder = zlib.decompressobj(31)
    total, tail = 0, b''
    with path.open('rb') as stream:
        while block := stream.read(65536):
            need(not decoder.eof, 'extra compressed member or trailing bytes')
            data = decoder.decompress(block)
            need(not decoder.unused_data and not decoder.unconsumed_tail, 'extra gzip payload')
            need(len(data) <= 68 * 1024**2, 'decompression block bound')
            total += len(data); tail = (tail + data)[-20480:]
    need(decoder.eof and decoder.flush() == b'', 'incomplete gzip envelope')
    return total, tail


def check_padding(total, tail, last_end):
    need(type(total) is int and type(last_end) is int and 0 <= last_end <= total
         and type(tail) is bytes, 'valid decompressed byte offsets')
    padding = total - last_end
    need(1024 <= padding <= 11264 and total % 10240 == 0 and padding <= len(tail)
         and tail[-padding:] == bytes(padding), 'tar end blocks or zero padding differ')
    return padding


def main():
    need(sys.flags.isolated and sys.flags.optimize == 0 and sys.dont_write_bytecode, 'isolated unoptimized -I -B required')
    need(len(sys.argv) == 2 and HEX.fullmatch(sys.argv[1]), 'exact source-control SHA argument required')
    plan_sha = sys.argv[1]
    plan = strict_json(file_bytes(PLAN, plan_sha)); validate_plan(plan)
    observation = strict_json(file_bytes(OBS, BASE_PINS[str(OBS)]))
    expected = strict_json(file_bytes(INV, BASE_PINS[str(INV)])); validate_inventory(expected, observation)
    before = inventory(expected); need(same(before, expected), 'original 819-member inventory changed')
    by_path = {item['path']: item for item in before.values()}
    for path, digest in {**plan['extra_controls'], str(PLAN): plan_sha}.items():
        value = row(path); need(value['kind'] == 'file' and value['sha256'] == digest, 'source control changed')
        if path in by_path:
            need(same(value, by_path[path]), 'duplicate source control differs')
        else:
            before['source-controls/' + path.lstrip('/')] = value; by_path[path] = value
    def frozen_json(name):
        item = before[name]; return strict_json(file_bytes(Path(item['path']), item['sha256']))
    receipt_names = [name for name in before if name.startswith('job-evidence/') and name.endswith('/receipt.json')]
    need(len(receipt_names) == 1, 'one failed audit attempt')
    receipt = frozen_json(receipt_names[0]); concrete = frozen_json('root-activation/concrete.json')
    need(type(receipt['inputs']) is dict and len(receipt['inputs']) == 794
         and same(receipt['inputs'], concrete['expected_input_sha256']), 'exact 794 original declared inputs')
    observer = str(CLOUD / 'evidence/observe-hol-completed-audit-failure-v1.py')
    need(set(receipt['inputs']) | {observer} == set(observation['controls']), 'exact observer-plus-declared control set')
    need(all(path in by_path and by_path[path]['sha256'] == digest for path, digest in receipt['inputs'].items()),
         'declared input identity differs')
    need(receipt['status'] == 'command_failed' and type(receipt['exit_code']) is int and receipt['exit_code'] == 1
         and same(receipt['command'], concrete['guard_command_argv']), 'failed guard command differs')
    failure = frozen_json('child-audit/guard-failure.json')
    need(failure['exception'] == "ValueError: Invalid isoformat string: '2026-12-10 13:53:49 UTC'"
         and failure['prior_group_scan'] is None, 'guard failure differs')
    terminal = frozen_json('outer/tool-terminal-collection.json'); outcome = frozen_json('outer/outer-outcome.json')
    need(terminal['tool'] == 'write_stdin' and type(terminal['session_id']) is int and terminal['session_id'] == 82422
         and type(terminal['arguments']['session_id']) is int and terminal['arguments']['session_id'] == 82422
         and type(terminal['tool_result']['exit_code']) is int and terminal['tool_result']['exit_code'] == 1
         and same(strict_json(terminal['tool_result']['output']), outcome), 'exact new failed terminal')
    transcript = before['outer/runner-combined-output.bin']
    raw = file_bytes(Path(transcript['path']), transcript['sha256']); envelope = outcome['runner_combined_output']
    need(base64.b64decode(envelope['data'], validate=True) == raw and envelope['sha256'] == transcript['sha256']
         and type(envelope['byte_count']) is int and envelope['byte_count'] == len(raw), 'complete failed runner transcript')
    need(not os.path.lexists(DEST), 'exclusive fresh output required')
    ancestors(DEST); need(DEST.parent.resolve(strict=True) == DEST.parent, 'canonical output parent')
    DEST.mkdir(); save(DEST / 'inventory-before.json', before)
    archive = DEST / 'whole-failed-audit-generation.tar.gz'
    with archive.open('xb') as stream:
        with gzip.GzipFile(filename='', fileobj=stream, mode='wb', mtime=0, compresslevel=1) as zipped:
            with tarfile.open(fileobj=zipped, mode='w|', format=tarfile.PAX_FORMAT) as tar:
                for name, expected_row in before.items():
                    path = Path(expected_row['path']); need(same(row(str(path)), expected_row), 'input changed before archive')
                    info = tar.gettarinfo(str(path), arcname=name)
                    info.pax_headers['mtime'] = str(decimal.Decimal(expected_row['mtime_ns']) / decimal.Decimal(10**9))
                    if expected_row['kind'] == 'file':
                        with opened(path, expected_row) as data: tar.addfile(info, data)
                    else: tar.addfile(info)
        stream.flush(); os.fsync(stream.fileno())
    archive_sha = sha(archive); seen, last_end = set(), 0
    with tarfile.open(archive, 'r:gz') as tar:
        for member in tar:
            name = member.name.rstrip('/')
            need(name in before and name not in seen, 'unexpected or duplicate archive member'); seen.add(name)
            payload_sha = None
            if member.isfile():
                with tar.extractfile(member) as data: payload_sha = hashlib.file_digest(data, 'sha256').hexdigest()
            check_member(member, before[name], payload_sha)
            last_end = member.offset_data + ((member.size + 511) // 512) * 512
    need(seen == set(before), 'incomplete archive membership')
    total, tail = complete_gzip(archive); padding = check_padding(total, tail, last_end)
    after = inventory(before); need(same(after, before) and sha(archive) == archive_sha, 'input/archive changed after readback')
    save(DEST / 'inventory-after.json', after)
    report = {'schema': 'hol_completed_audit_failed_generation_preservation_v1',
        'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'archive': {'path': str(archive), 'sha256': archive_sha, 'bytes': archive.stat().st_size},
        'inventory_before_sha256': sha(DEST / 'inventory-before.json'), 'inventory_after_sha256': sha(DEST / 'inventory-after.json'),
        'original_inventory_sha256': BASE_PINS[str(INV)], 'source_control_plan_sha256': plan_sha,
        'original_members': 819, 'members': len(seen), 'original_file_bytes': 584261704,
        'all794_declared_inputs_preserved': True, 'single_gzip_envelope_crc_size_eof_checked': True,
        'complete_tar_membership_bytes_metadata_checked': True, 'tar_end_zero_padding_bytes': padding,
        'outer_session': 82422, 'outer_exit_code': 1, 'auditor_reached': False,
        'original42729_terminal_still_lost': True, 'accepted_HOL_replay_units_unchanged': 242,
        'originals_unchanged': True, 'whole_generation_preserved': True, 'kernel_executed': False,
        'usable_as_origin': False, 'proof_acceptance': False, 'full_port_complete': False,
        'scope': 'Readonly failed-audit preservation only; no audit, compiler, repair, origin or proof acceptance.'}
    save(DEST / 'archive-manifest.json', report)
    need(same(inventory(before), before) and sha(archive) == archive_sha, 'final preservation identities changed')
    print(json.dumps({'manifest': str(DEST / 'archive-manifest.json'), 'manifest_sha256': sha(DEST / 'archive-manifest.json'),
                      'archive': report['archive'], 'members': len(seen), 'proof_acceptance': False, 'full_port_complete': False}))


if __name__ == '__main__': main()
