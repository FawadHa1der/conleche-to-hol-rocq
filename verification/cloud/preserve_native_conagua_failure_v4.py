#!/usr/bin/env python3
"""Source-reviewed failed-attempt-only ConAgua archive, with retained byte/identity guards.

No execution, locks, /proc scans or import-time evidence reads. Actual use needs
root's separately anchored, collected terminal/audit and raw absence records.
"""
import argparse
import collections
import contextlib
import datetime
import gzip
import hashlib
import json
import math
import os
from pathlib import Path
import re
import stat
import tarfile
import zlib

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
SELF_SOURCE = CLOUD / 'preserve_native_conagua_failure_v4.py'
PROOF = Path('/workspace/.proof-native')
PROJECT = PROOF / 'native-builds/v1/con-agua'
OUTPUT = PROOF / 'native-core-attempts/conagua-default-v1'
ATTEMPT = PROOF / 'native-core-jobs-v1/conagua/20261204T062720-214457ab7b844ec0a7f93e59cbbafd99'
LAUNCH = CLOUD / 'native-conagua-root-serial-launch-plan-v1.json'
LAUNCH_SHA = '5492e6f44d18e0959b1e969515677b8c9526f3818d791945b12d966fee660de1'
AUDITOR = CLOUD / 'review_native_conagua.py'
AUDITOR_SHA = 'd6822f2384f38d50c82b0cfd4e1c4ac2da865e3a7f455fbb20d65b0cd226798c'
PYTHON_ALIAS = Path('/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3')
PYTHON_TARGET = PYTHON_ALIAS.with_name('python3.12')
PYTHON_SHA = 'fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'
FIXED_CONTROLS = {
    CLOUD/'review_native_conleche_v2.py': 'df7e701cee75170e43471118bd8307778a8b910861f3453c219cb3e6225e62dc',
    CLOUD/'hol_evidence.py': 'd64aff2e146cdeee8f11af1d85c46eb8d8847d69efbf90264862847a4f12efaa',
    CLOUD/'evidence/launch-native-conagua-default-actual-v1.py': '7e5aa09ac5b0602f413d945fe1883b7099c0c7ce611a4c229a63cafc15565c36',
}
FLAGS = {'proof_acceptance': False, 'full_port_complete': False}
FAILURE_FLAGS = {**FLAGS, 'build_integrity_accepted': False, 'successful_native_audit_run': False}
REF_KEYS = {'outer_collection', 'outer_outcome', 'preflight', 'group_absence',
            'root_failure_observation', 'receipt', 'phase', 'artifacts', 'outer_log', 'build_log', 'freshness_log', 'worker_command_log'}
PART_LIMIT = 64 * 1024**2
SPLIT_THRESHOLD = 100_000_000
FAILURE_ERROR = 'RuntimeError: Compiler reported an admitted declaration'
FAILURE_ANCHORS = {
    'receipt': 'db73551a6ff00bfbff6e8e2734f79fed2a57ddc6fd893de17de81b5638bd0d80',
    'phase': '0213231f35d7459c94bc6052f27c7aab858fd2d8dc9323435568b167c85bf777',
    'artifacts': '6c03be0f1e7f5e8e3e225d06730dd71994e88468de7374b10915890c0de814ae',
    'outer_collection': 'b48ef569256b5a0029814e2210b58d51fae530c93afca8d392a753be98f277ff',
    'outer_outcome': '6c71e0846a9acb5e6f4aa5e3fce99ae9807d6f802764ea8e1330507ea22b9fa5',
    'preflight': '1920e985a6c4bd067f1716e8cd4cfc6800a181793d53269acad0753d87878714',
    'group_absence': '82f959d6b8cdbb7a9dac65d6ce29f508e71cdf5496af543feb8e73b198996702',
    'root_failure_observation': '26f8abadd4932a1b520dad5fb3c2e294abfc93c0f612a724ebbdce41425a1dbb',
    'build_log': '72f745e2edf9476006507133fa5bcbda511f7dda703f83dbef989ebdcfd6b383',
    'freshness_log': 'ec1ea2e4c4922b391563147b7d63fd70b851d0aecc7a01b359b9c7c6ad5e167d',
    'worker_command_log': '93946c84adafb35d119166f53ab86de19569acfbbf7b1ddfaf86085aed1294bd',
    'outer_log': '4282e5a9a14bae16a149c4e009dbcca104eb6570e368908a25d7a920be683cec',
}
EXPECTED_WARNINGS = [
    {'level': 'warning', 'package': 'project', 'trace': 'lib/lean/ConLeche/Challenge.trace',
     'message': 'vendor/con-leche/ConLeche/Challenge.lean:%d:8: declaration uses `sorry`' % line}
    for line in (123, 132)]
CONTROL_SUFFIXES = {'.py', '.md', '.json', '.log', '.txt', '.lean', '.trace', '.ml', '.sh', '.diff', '.patch'}
EVIDENCE_CONTROL_DIRECTORIES = frozenset({
    'native-conagua-default-actual-launch-v1', 'native-conagua-default-failure-v1',
    'native-core-worker-source-v1', 'native-conagua-audit-source-v1',
    'native-conagua-root-review-v1', 'native-conagua-independent-audit-v1',
    'native-conagua-preservation-source-v1', 'native-conagua-preservation-source-v2',
    'native-conagua-preserver-independent-rejection-v1', 'native-conagua-preserver-independent-review-v2',
    'native-conagua-failure-preserver-development-v3', 'native-conagua-failure-preserver-development-v4',
    'native-conagua-failure-preserver-source-v3', 'native-conagua-failure-preserver-source-v4',
    'native-conagua-failure-preserver-independent-review-v3', 'native-conagua-failure-preserver-independent-review-v4',
    'native-conagua-failure-preserver-root-review-v4', 'native-conagua-failure-preservation-request-v4',
    'native-conagua-failure-preservation-launch-v4',
})


def require(value, message):
    if not value:
        raise ValueError(message)


def digest(value):
    require(type(value) is str and re.fullmatch('[0-9a-f]{64}', value), 'invalid explicit SHA256')
    return value


def strict_json(text):
    def pairs(rows):
        out = {}
        for key, value in rows:
            require(key not in out, 'duplicate JSON key')
            out[key] = value
        return out
    def floating(value):
        out = float(value)
        require(math.isfinite(out), 'nonfinite JSON float')
        return out
    return json.loads(text, object_pairs_hook=pairs, parse_float=floating,
                      parse_constant=lambda value: require(False, 'nonfinite JSON constant'))


def read(path):
    """Convenience for external fixture readers; terminal code uses Observer.json."""
    return strict_json(Path(path).read_bytes())


def absolute(value):
    require(type(value) is str, 'path must be a string')
    p = Path(value)
    require(p.is_absolute() and '..' not in p.parts and str(p) == value, 'noncanonical lexical path')
    return p


def source_scope(path, git_metadata=False):
    """Pure lexical allowlist, run before metadata, resolution, opening or copying.

    Allowed original trees and control locations are fixed by source. The
    caller cannot extend this scope by supplying a digest or a map entry.
    Subsequent real-ancestry/leaf/inode guards still apply independently.
    """
    path = absolute(str(path))
    selected = any(path.is_relative_to(root) for root in (PROJECT, OUTPUT, ATTEMPT))
    if '.git' in path.parts:
        require(git_metadata and selected, 'Git metadata is not a caller control')
    if selected:
        return path
    if path in (PYTHON_ALIAS, PYTHON_TARGET, SELF_SOURCE):
        return path
    if path == PROOF/'cloud-bootstrap/native-conagua-default-v1.log':
        return path  # The exact selected outer log, not its containing directory.
    if path.parent == CLOUD and path.suffix in CONTROL_SUFFIXES:
        return path
    exact_metadata = {
        ROOT/'verification/CLOUD_HANDOFF.json', ROOT/'verification/STATUS.md',
        CLOUD/'evidence/launch-native-conagua-default-actual-v1.py',
        CLOUD/'evidence/native-staging-v1/con-agua-source-inventory.json',
        CLOUD/'evidence/native-staging-v1/kraken-source-inventory.json',
        CLOUD/'evidence/native-toolchain-v1/install-20261203T230454Z-ud4m4adg/receipt.json',
        CLOUD/'evidence/native-toolchain-v1/install-20261203T230454Z-ud4m4adg/conagua-inventory.json.gz',
    }
    if path in exact_metadata:
        return path
    for name in EVIDENCE_CONTROL_DIRECTORIES:
        directory = CLOUD/'evidence'/name
        if path.is_relative_to(directory) and path != directory:
            compressed_diagnostic = (name == 'native-conagua-default-failure-v1' and
                                     path.parent == directory and path.name in ('artifacts.json.gz', 'samples.jsonl.gz'))
            require(path.suffix in CONTROL_SUFFIXES or compressed_diagnostic,
                    'unsupported payload in repository control directory')
            return path
    raise ValueError('source-scope refusal before read: ' + str(path))


def metadata(path):
    s = path.lstat()
    return {key: getattr(s, 'st_' + key) for key in
            ('mode', 'uid', 'gid', 'dev', 'ino', 'nlink', 'size', 'mtime_ns', 'ctime_ns')}


def dir_identity(path):
    s = metadata(path)
    require(stat.S_ISDIR(s['mode']), 'real directory ancestry required: ' + str(path))
    return {key: s[key] for key in ('mode', 'uid', 'gid', 'dev', 'ino')}


def ancestry(paths):
    rows = {}
    for path in paths:
        for parent in reversed(path.parents):
            rows[str(parent)] = dir_identity(parent)
    return rows


def verify_ancestry(rows):
    for name, expected in rows.items():
        require(dir_identity(Path(name)) == expected, 'ancestor identity changed')


def file_record(path, retain=False, exclusive=False):
    """One read supplies both digest and optional JSON bytes, with same-inode checks."""
    ancestry([path])
    before = metadata(path)
    require(stat.S_ISREG(before['mode']), 'regular file leaf required: ' + str(path))
    require(not exclusive or before['nlink'] == 1, 'exclusive output ownership required')
    h, chunks = hashlib.sha256(), []
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK
    fd = os.open(path, flags)
    with os.fdopen(fd, 'rb') as stream:
        f = os.fstat(stream.fileno())
        require(all(getattr(f, 'st_' + key) == value for key, value in before.items()), 'opened file identity differs')
        while block := stream.read(1024**2):
            h.update(block)
            if retain:
                chunks.append(block)
        f = os.fstat(stream.fileno())
        require(all(getattr(f, 'st_' + key) == value for key, value in before.items()), 'file changed while reading')
    require(metadata(path) == before, 'file identity changed while reading')
    return {**before, 'kind': 'file', 'sha256': h.hexdigest()}, b''.join(chunks) if retain else None


def sha(path):
    return file_record(Path(path))[0]['sha256']


class Observer:
    def __init__(self):
        self.files = {}
        self.aliases = {}
        self.ancestors = {}

    def file(self, path, expected, json_data=False, exclusive=False):
        path = source_scope(path); digest(expected)
        current = ancestry([path])
        for name, row in current.items():
            require(name not in self.ancestors or self.ancestors[name] == row, 'ancestor changed between controls')
            self.ancestors[name] = row
        if path.is_symlink():
            require(path == PYTHON_ALIAS and expected == PYTHON_SHA and not json_data and not exclusive,
                    'unknown control leaf alias')
            row = identity(path)
            require(row['resolved'] == str(PYTHON_TARGET) and not PYTHON_TARGET.is_symlink(), 'Python alias target differs')
            require(path not in self.aliases or self.aliases[path] == row, 'Python alias identity changed')
            self.aliases[path] = row
            answer = self.file(PYTHON_TARGET, expected)
            require(identity(path) == row, 'Python alias changed during target read')
            return answer
        row, raw = file_record(path, retain=json_data, exclusive=exclusive)
        require(row['sha256'] == expected, 'anchored bytes differ: ' + str(path))
        require(path not in self.files or self.files[path] == row, 'input identity changed')
        self.files[path] = row
        return strict_json(raw) if json_data else row

    def json(self, ref):
        require(type(ref) is dict and set(ref) == {'path', 'sha256'}, 'invalid reference')
        return self.file(absolute(ref['path']), digest(ref['sha256']), json_data=True)

    def recheck(self):
        verify_ancestry(self.ancestors)
        for path, row in self.aliases.items():
            source_scope(path)
            require(identity(path) == row, 'retained Python alias changed')
        for path, expected in self.files.items():
            source_scope(path)
            require(file_record(path)[0] == expected, 'retained input changed: ' + str(path))
        verify_ancestry(self.ancestors)
        for path, row in self.aliases.items():
            source_scope(path)
            require(identity(path) == row, 'retained Python alias changed')


def primitive_int(value, minimum=0):
    require(type(value) is int and value >= minimum, 'primitive integer required')
    return value


def false_flags(row):
    require(all(row.get(key) is False for key in FLAGS), 'false acceptance flags required')


def stamp(value):
    require(type(value) is str, 'timestamp must be a string')
    t = datetime.datetime.fromisoformat(value.replace('Z', '+00:00'))
    require(t.tzinfo is not None and t.utcoffset() == datetime.timedelta(0), 'UTC timestamp required')
    return t


def leader_gate(row):
    require(type(row) is dict and set(row) == {'pid', 'state', 'ppid', 'pgrp', 'start_ticks', 'rss_bytes'}, 'leader fields differ')
    for key in ('pid', 'ppid', 'pgrp', 'start_ticks'):
        primitive_int(row[key], 1)
    primitive_int(row['rss_bytes'])
    require(row['state'] in ('R', 'S', 'D', 'Z', 'T', 't', 'X', 'x', 'K', 'W', 'P', 'I'), 'unknown leader state')
    require(row['pgrp'] == row['pid'], 'leader must own group')


def collection_gate(row, schema, session=None, expected_exit=1):
    require(row.get('schema') == schema and type(row.get('arguments')) is dict and
            type(row.get('tool_result')) is dict, 'collection schema differs')
    false_flags(row); stamp(row['recorded_utc'])
    result = row['tool_result']
    require(primitive_int(result['exit_code']) == expected_exit and type(result['output']) is str, 'collection exit differs')
    require(row['tool'] in ('write_stdin', 'exec_command'), 'unknown collection tool')
    top, nested = row.get('session_id'), row['arguments'].get('session_id')
    if row['tool'] == 'write_stdin':
        primitive_int(top, 1); require(nested == top and type(nested) is int, 'session identifiers differ')
    else:
        require(top is None and nested is None, 'synchronous collection has a session')
    if session is not None:
        require(row['tool'] == 'write_stdin' and top == session, 'wrong original outer session')
    return strict_json(result['output'])


def group_gate(scan, receipt_ref, outcome):
    require(set(scan) == {'schema', 'receipt', 'leader', 'started_utc', 'finished_utc',
                         'observations', 'members', 'errors', 'disappeared', *FLAGS}, 'group scan fields differ')
    require(scan['schema'] == 'native_conagua_post_terminal_group_absence_v1' and scan['receipt'] == receipt_ref,
            'group scan receipt/schema differs')
    false_flags(scan); leader_gate(scan['leader'])
    require(stamp(outcome['finished_utc']) <= stamp(scan['started_utc']) <= stamp(scan['finished_utc']), 'scan before terminal')
    for key in ('observations', 'members', 'errors', 'disappeared'):
        require(type(scan[key]) is list, 'scan array required')
    require(scan['members'] == [] and scan['errors'] == [], 'group members/errors observed')
    seen, identities = set(), set()
    for row in scan['observations']:
        require(set(row) == {'pid', 'pgrp', 'start_ticks', 'state', 'raw_stat'}, 'observation fields differ')
        for key in ('pid', 'pgrp', 'start_ticks'):
            primitive_int(row[key], 1)
        require(row['state'] in ('R', 'S', 'D', 'Z', 'T', 't', 'X', 'x', 'K', 'W', 'P', 'I'), 'unknown proc state')
        require(type(row['raw_stat']) is str, 'raw stat required')
        match = re.fullmatch(r'([0-9]+) \((.*)\) ([\s\S]+)', row['raw_stat'].rstrip('\n'))
        require(match is not None, 'invalid raw stat')
        fields = match[3].split()
        require(len(fields) >= 20 and fields[0] == row['state'] and int(match[1]) == row['pid'] and
                int(fields[2]) == row['pgrp'] and int(fields[19]) == row['start_ticks'], 'raw stat identity disagrees')
        require(all(re.fullmatch(r'-?[0-9]+', value) for value in fields[1:]), 'raw stat numeric field differs')
        require(row['pid'] not in seen and (row['pid'], row['start_ticks']) not in identities, 'duplicate observation')
        seen.add(row['pid']); identities.add((row['pid'], row['start_ticks']))
        require(row['pgrp'] != scan['leader']['pgrp'], 'owned group member observed')
    disappeared = scan['disappeared']
    for pid in disappeared:
        primitive_int(pid, 1)
    require(len(set(disappeared)) == len(disappeared) and not seen.intersection(disappeared), 'duplicate/disagreed disappeared pid')


def terminal_gate(spec, watch):
    require(set(spec) == {'schema', 'authorization', 'preserver_sha256', 'references',
                         'extra_controls', 'output_directory', *FAILURE_FLAGS}, 'spec keys')
    require(spec['schema'] == 'native_conagua_failed_attempt_preservation_request_v4' and
            spec['authorization'] == 'root_authorized_readonly_failed_attempt_after_collected_exit1_and_group_absence',
            'explicit failed-attempt coordinator authorization required')
    require(all(spec[k] is False for k in FAILURE_FLAGS), 'failure preservation cannot accept build/audit')
    watch.file(Path(__file__).absolute(), digest(spec['preserver_sha256']))
    refs = spec['references']; require(type(refs) is dict and set(refs) == REF_KEYS, 'failure packet incomplete')
    require({key: refs[key]['sha256'] for key in refs} == FAILURE_ANCHORS, 'different failed generation anchors')
    keys = ['outer_collection', 'outer_outcome', 'preflight', 'group_absence', 'root_failure_observation']
    packet = {k: watch.json(refs[k]) for k in keys}
    collection, outcome, preflight, scan, diagnosis = (packet[k] for k in keys)
    require(outcome.get('schema') == 'native_conagua_default_actual_outer_outcome_v1' and
            preflight.get('schema') == 'native_conagua_default_actual_launch_preflight_v1', 'outer/preflight schema differs')
    false_flags(outcome); false_flags(preflight)
    require(primitive_int(outcome['outer_exit_code']) == 1, 'outer must retain exit one')
    require(stamp(preflight['recorded_utc']) <= stamp(outcome['started_utc']) <= stamp(outcome['finished_utc']), 'outer timestamps reversed')
    require(collection_gate(collection, 'native_conagua_default_actual_outer_session_collection_v1', 2970, 1) == outcome,
            'collection/outcome mismatch')
    require(stamp(outcome['finished_utc']) <= stamp(collection['recorded_utc']), 'collection predates terminal')
    group_gate(scan, refs['receipt'], outcome)
    expected_paths = {'receipt': ATTEMPT/'receipt.json', 'phase': OUTPUT/'phase.json',
                      'artifacts': OUTPUT/'artifacts.json', 'build_log': OUTPUT/'build.log',
                      'freshness_log': OUTPUT/'freshness.log', 'worker_command_log': ATTEMPT/'command.log'}
    for key, path in expected_paths.items():
        require(absolute(refs[key]['path']) == path, 'wrong failed generation path')
    launch = watch.json({'path': str(LAUNCH), 'sha256': LAUNCH_SHA})
    require(outcome['command_argv'] == preflight['command_argv'] == launch['command_argv'], 'launch differs')
    receipt, phase, artifacts = (watch.json(refs[k]) for k in ('receipt', 'phase', 'artifacts'))
    require(type(receipt['schema']) is int and receipt['schema'] == 1 and receipt['status'] == 'command_failed' and
            primitive_int(receipt['exit_code']) == 1 and receipt['failure'] == 'RuntimeError: nonzero command exit', 'receipt is not exact recorded failure')
    require('outputs' not in receipt and receipt['expected_outputs'] == [str(OUTPUT/'phase.json'), str(OUTPUT/'artifacts.json')],
            'failed receipt does not attest output hashes')
    require(receipt['leader'] == scan['leader'], 'receipt/scan leader differs'); leader_gate(receipt['leader'])
    require(stamp(receipt['started_utc']) <= stamp(receipt['finished_utc']) <= stamp(outcome['finished_utc']), 'receipt timestamps differ')
    require(type(phase['schema']) is int and phase['schema'] == 1 and phase['status'] == 'failed' and
            phase['phase'] == 'conagua' and phase['error'] == FAILURE_ERROR, 'phase is not exact admitted-declaration failure')
    false_flags(receipt); false_flags(phase)
    require(phase['artifact_inventory_sha256'] == refs['artifacts']['sha256'], 'phase/artifact anchor differs')
    argv = launch['command_argv']; divider = argv.index('--'); outer, child = argv[3:divider], argv[divider+1:]
    options = {}
    require(len(outer) % 2 == 0, 'invalid frozen outer argv')
    for i in range(0, len(outer), 2):
        options.setdefault(outer[i], []).append(outer[i+1])
    require(receipt['command'] == child and receipt['cwd'] == options['--cwd'][0], 'failed worker command differs')
    require(options['--evidence'] == [str(ATTEMPT.parent)] and options['--output'] == receipt['expected_outputs'], 'runner paths differ')
    normalized_inputs = {str(PYTHON_TARGET if Path(name) == PYTHON_ALIAS else Path(name)): value
                         for name, value in launch['command_inputs_sha256'].items()}
    require(receipt['inputs'] == normalized_inputs and set(options['--input']) == set(launch['command_inputs_sha256']), 'input contract differs')
    require(receipt['executable'] == {'path': str(PYTHON_TARGET), 'sha256': PYTHON_SHA}, 'runner executable differs')
    runner_sha = launch['command_inputs_sha256'][str(CLOUD/'linux_job.py')]
    worker_path = Path(child[3]); worker_sha = launch['command_inputs_sha256'][str(worker_path)]
    require(receipt['runner_sha256'] == runner_sha and phase['worker_sha256'] == worker_sha, 'frozen producer identity differs')
    require(phase['runner'] == {'parent_pid': receipt['leader']['ppid'], 'runner_sha256': runner_sha,
                               'reserve_gib': 7.0, 'rss_gib': 16.0, 'timeout_seconds': 43200.0}, 'worker parent contract differs')
    policy = receipt['policy']
    require(primitive_int(policy['rss_cap_bytes']) == 16*1024**3 and primitive_int(policy['reserve_bytes']) == 7*1024**3 and
            type(policy['timeout_seconds']) in (int, float) and policy['timeout_seconds'] == 43200 and
            type(policy['sampling_seconds']) in (int, float) and policy['sampling_seconds'] == 0.1, 'recorded policy differs')
    require(set(receipt['evidence_files']) == {'admission.json', 'command.log', 'request.json', 'samples.jsonl'} and
            set(p.name for p in ATTEMPT.iterdir()) == {'receipt.json', *receipt['evidence_files']}, 'failed raw attempt membership differs')
    for name, expected in receipt['evidence_files'].items():
        watch.file(ATTEMPT/name, digest(expected))
    request = watch.json({'path': str(ATTEMPT/'request.json'), 'sha256': receipt['evidence_files']['request.json']})
    require(request['command'] == receipt['command'] and request['cwd'] == receipt['cwd'] and
            request['policy'] == receipt['policy'] and request['inputs'] == receipt['inputs'] and
            request['expected_outputs'] == receipt['expected_outputs'] and request['executable'] == receipt['executable'] and
            request['runner_sha256'] == receipt['runner_sha256'] and type(request['schema']) is int and request['schema'] == 1 and
            request['status'] == 'not_started' and request['exit_code'] is None and request['failure'] is None, 'raw request differs')
    false_flags(request)
    targets = ['ConAgua', 'ConAguaAsm', 'ConLeche', 'ConRonArena', 'ConRonBridge']
    require(phase['expected_targets'] == targets and len(phase['commands']) == 2, 'default-target pair differs')
    command_flags = [['--no-cache', '--rehash', '--verbose'], ['--no-cache', '--no-build', '--rehash']]
    for command, flags, key in zip(phase['commands'], command_flags, ('build_log', 'freshness_log')):
        expected = [str(PYTHON_ALIAS), '-I', '-B', str(PROJECT/'scripts/lake'), *flags, 'build', *targets]
        require(command['argv'] == expected and command['cwd'] == str(PROJECT) and
                primitive_int(command['exit_code']) == 0 and command['log'] == Path(refs[key]['path']).name and
                command['log_sha256'] == refs[key]['sha256'], 'recorded child build/freshness contract differs')
    require(outcome['outer_log'] == refs['outer_log']['path'] and
            refs['worker_command_log']['sha256'] == receipt['evidence_files']['command.log'], 'log anchor differs')
    for key in ('outer_log', 'build_log', 'freshness_log', 'worker_command_log'):
        watch.file(absolute(refs[key]['path']), digest(refs[key]['sha256']))
    require(diagnosis['schema'] == 'native_conagua_default_failure_root_observation_v1' and
            diagnosis['status'] == 'failed_on_upstream_admitted_declarations' and
            all(diagnosis[k] is False for k in FAILURE_FLAGS) and
            primitive_int(diagnosis['outer_exit_code']) == 1 and primitive_int(diagnosis['outer_session_id']) == 2970 and
            diagnosis['phase_error'] == FAILURE_ERROR and diagnosis['receipt_path'] == refs['receipt']['path'] and
            diagnosis['receipt']['sha256'] == refs['receipt']['sha256'], 'root diagnostic failure scope differs')
    require(diagnosis['build_and_no_build_freshness_exit_codes'] == [0, 0] and
            all(type(value) is int for value in diagnosis['build_and_no_build_freshness_exit_codes']), 'diagnostic child exits differ')
    require(artifacts['missing_expected_files'] == diagnosis['missing_expected_files'] == [] and
            artifacts['warnings_and_errors'] == diagnosis['warnings'], 'diagnostic artifact/warning records differ')
    admitted = [r for r in artifacts['warnings_and_errors'] if 'declaration uses' in r.get('message', '').lower() and 'sorry' in r.get('message', '').lower()]
    require(admitted == EXPECTED_WARNINGS, 'admitted-declaration records differ')
    require(set(artifacts['files']) == {'project', 'Kraken', 'warning_log_store'}, 'artifact owners differ')
    owner_roots = {'project': PROJECT/'.lake/build', 'Kraken': PROJECT/'.lake/packages/Kraken/.lake/build', 'warning_log_store': PROJECT/'_tmp/lake-cache-v2'}
    claims = {}
    for owner, entries in artifacts['files'].items():
        require(len(entries) == diagnosis['artifact_inventory_file_counts'][owner] and
                sum(r['bytes'] for r in entries.values()) == diagnosis['artifact_inventory_bytes'][owner], 'recorded artifact totals differ')
        for relative, record in entries.items():
            require(str(Path(relative)) == relative and not Path(relative).is_absolute() and '..' not in Path(relative).parts, 'unsafe artifact path')
            primitive_int(record['bytes']); digest(record['sha256'])
            claims[owner_roots[owner]/relative] = record
    for name, row in diagnosis['references'].items():
        path = absolute(name)
        watch.file(path, digest(row['sha256']))
    for relative, row in diagnosis['snapshots'].items():
        require(not Path(relative).is_absolute() and '..' not in Path(relative).parts, 'unsafe diagnostic snapshot path')
        watch.file(ROOT/relative, digest(row['sha256']))
    for path, expected in FIXED_CONTROLS.items():
        watch.file(path, expected)
    for key in ('original_plan', 'source_review'):
        watch.json(launch[key])
    for entries in (launch['review_refs'], launch['command_inputs_sha256'], spec['extra_controls'], receipt['inputs']):
        require(type(entries) is dict, 'control map required')
        for name, expected in entries.items():
            watch.file(absolute(name), digest(expected))
    watch.recheck()
    return {'scope': 'Raw failed-attempt preservation only; no successful native audit or accepted build integrity.',
        'outer_exit_code': 1, 'runner_status': receipt['status'], 'runner_failure': receipt['failure'], 'phase_error': phase['error'],
        'recorded_child_exit_codes': [0, 0], 'recorded_warning_count': len(artifacts['warnings_and_errors']),
        'admitted_warning_records': admitted, 'root_failure_observation': refs['root_failure_observation'],
        'recorded_artifact_counts': diagnosis['artifact_inventory_file_counts'], 'recorded_artifact_bytes': diagnosis['artifact_inventory_bytes'],
        'selected_tool_distribution_copied': False, 'failed_runner_attests_phase_or_artifact_output_hashes': False,
        'git_metadata_payload_excluded_external_Git_storage_not_traversed': True, **FAILURE_FLAGS}, claims


def identity(path):
    row = metadata(path)
    original = dict(row)
    if stat.S_ISREG(row['mode']):
        return file_record(path)[0]
    if stat.S_ISDIR(row['mode']):
        row.update(kind='directory')
    elif stat.S_ISLNK(row['mode']):
        row.update(kind='symlink', link_target=os.readlink(path), resolved=str(path.resolve(strict=True)))
    else:
        raise ValueError('unsupported special node: ' + str(path))
    require(metadata(path) == original, 'node changed during read')
    return row


def walk(path):
    yield path
    if stat.S_ISDIR(path.lstat().st_mode):
        for child in sorted(path.iterdir()):
            yield from walk(child)


def inventory(roots, controls):
    rows, by_path = {}, {}
    for root in roots.values():
        require(root in (PROJECT, OUTPUT, ATTEMPT), 'unselected inventory root')
        source_scope(root)
    for path in controls:
        source_scope(path)
    bindings = ancestry([*roots.values(), *controls])
    for label, root in roots.items():
        dir_identity(root)
        for p in walk(root):
            source_scope(p, git_metadata=True)
            name = label + ('/' + str(p.relative_to(root)) if p != root else '')
            row = {'original_path': str(p), 'archive_payload': '.git' not in p.relative_to(root).parts, **identity(p)}
            require(str(p) not in by_path, 'overlapping original roots')
            rows[name] = row; by_path[str(p)] = row
    for p, expected in sorted(controls.items()):
        require('.git' not in p.parts, 'Git metadata cannot be an external control')
        row = identity(p)
        if row['kind'] == 'symlink':
            require(p == PYTHON_ALIAS and expected == PYTHON_SHA and row['resolved'] == str(PYTHON_TARGET) and
                    controls.get(PYTHON_TARGET) == expected, 'unknown or incomplete control alias')
        else:
            require(row['kind'] == 'file' and row['sha256'] == expected, 'control differs')
        if str(p) in by_path:
            require(all(by_path[str(p)][k] == v for k, v in row.items()), 'repeated control identity differs')
        else:
            row = {'original_path': str(p), 'archive_payload': True, **row}
            rows['controls/' + str(p).lstrip('/')] = row; by_path[str(p)] = row
    groups = collections.defaultdict(list)
    for row in rows.values():
        if row['kind'] == 'file':
            groups[(row['dev'], row['ino'])].append(row)
        elif row['kind'] == 'symlink' and row['archive_payload']:
            target = by_path.get(row['resolved'])
            require(target is not None and target['archive_payload'] and '.git' not in Path(row['resolved']).parts,
                    'payload alias escapes archive or targets excluded Git')
    for members in groups.values():
        ownership = {r['original_path'] for r in members}
        require(len({r['archive_payload'] for r in members}) == 1, 'Git/payload inode sharing forbidden')
        require(all(r['nlink'] == len(ownership) for r in members), 'unlisted external hardlink owner')
        require(len({(r['size'], r['sha256']) for r in members}) == 1, 'hardlink bytes differ')
    verify_ancestry(bindings)
    return {'schema': 'native_conagua_failed_attempt_preservation_inventory_v4', 'entries': rows,
        'ancestor_bindings': bindings, 'atime_excluded': True,
        'external_ancestor_directory_times_and_nlink_excluded': True,
        'git_metadata_hashed_but_not_archived': True, 'external_git_storage_not_traversed_or_copied': True, **FLAGS}


def destination_guard(destination, roots, controls):
    require(destination.parent == CLOUD/'evidence' and destination.name == 'native-conagua-default-failure-preservation-v4', 'wrong new destination')
    rows = ancestry([destination, *roots.values(), *controls])
    require(not destination.exists() and not destination.is_symlink(), 'no resume or overwrite')
    for path in [*roots.values(), *controls]:
        require(not destination.is_relative_to(path) and not path.is_relative_to(destination), 'input/output overlap')
    # Every ancestor is a real directory, so lexical and resolved containment agree.
    require(destination.parent.resolve(strict=True) == destination.parent, 'output parent not canonical')
    return rows


class Outputs:
    """All produced files and directory memberships stay retained through publication."""
    def __init__(self, destination, ancestor_rows):
        self.destination = destination
        self.ancestors = ancestor_rows
        self.files, self.directories = {}, {}
        verify_ancestry(self.ancestors)
        with self.parent_fd(destination.parent, self.ancestors[str(destination.parent)]) as fd:
            os.mkdir(destination.name, dir_fd=fd)
        self.directories[destination] = dir_identity(destination)

    @staticmethod
    @contextlib.contextmanager
    def parent_fd(path, expected):
        fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
        try:
            s = os.fstat(fd)
            require(all(getattr(s, 'st_' + key) == value for key, value in expected.items()), 'write-parent inode differs')
            yield fd
        finally:
            os.close(fd)

    def recheck(self):
        verify_ancestry(self.ancestors)
        for path, row in self.directories.items():
            require(dir_identity(path) == row, 'output directory identity changed')
        observed = set(walk(self.destination))
        require(observed == set(self.directories) | set(self.files), 'output membership changed')
        for path, row in self.files.items():
            require(file_record(path, exclusive=True)[0] == row, 'retained output changed: ' + str(path))
        verify_ancestry(self.ancestors)

    def before_write(self, path):
        self.recheck()
        require(path.parent in self.directories and not path.exists() and not path.is_symlink(), 'output path not fresh')

    @contextlib.contextmanager
    def open_new(self, path):
        self.before_write(path)
        with self.parent_fd(path.parent, self.directories[path.parent]) as parent:
            fd = os.open(path.name, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600, dir_fd=parent)
        with os.fdopen(fd, 'wb') as stream:
            require(os.fstat(stream.fileno()).st_nlink == 1, 'new output is not exclusively owned')
            yield stream
            stream.flush(); os.fsync(stream.fileno()); os.fchmod(stream.fileno(), 0o444)

    def capture(self, path, expected=None):
        row = file_record(path, exclusive=True)[0]
        require(expected is None or row['sha256'] == expected, 'written bytes differ')
        require(path not in self.files, 'output already retained')
        self.files[path] = row
        return {'path': str(path), 'sha256': row['sha256']}

    def save(self, path, row):
        raw = (json.dumps(row, indent=2, sort_keys=True, allow_nan=False)+'\n').encode()
        return self.bytes(path, raw)

    def bytes(self, path, raw):
        with self.open_new(path) as stream:
            stream.write(raw)
        return self.capture(path, hashlib.sha256(raw).hexdigest())

    def mkdir(self, path):
        self.before_write(path)
        with self.parent_fd(path.parent, self.directories[path.parent]) as parent:
            os.mkdir(path.name, dir_fd=parent)
        self.directories[path] = dir_identity(path)


def write_archive(path, before, before_ref, output_stream=None):
    def canonical_owner(info):
        # Numeric owner IDs are the preserved filesystem identity. Empty names
        # prevent name-based remapping during future extraction on another host.
        info.uname = info.gname = ''
        return info
    with (contextlib.nullcontext(output_stream) if output_stream is not None else path.open('xb')) as out:
        with gzip.GzipFile(filename='', mode='wb', fileobj=out, compresslevel=1, mtime=0) as zipped:
            with tarfile.open(mode='w|', fileobj=zipped, format=tarfile.PAX_FORMAT, dereference=False) as tar:
                for name, row in sorted(before['entries'].items()):
                    if row['archive_payload']:
                        source_scope(row['original_path'])
                        tar.add(row['original_path'], arcname=name, recursive=False, filter=canonical_owner)
                tar.add(before_ref['path'], arcname='preservation/inventory-before.json', recursive=False, filter=canonical_owner)
        out.flush(); os.fsync(out.fileno())


class TarEnvelope:
    """Independent physical tar framing; never stores ordinary member payloads."""
    BLOCK = 512
    PAX_LIMIT = 1024**2

    def __init__(self):
        self.state = 'header'
        self.header = bytearray()
        self.total = 0
        self.remaining = 0
        self.padding = 0
        self.pax_body = None
        self.pending_pax = None
        self.end_start = None
        self.members = 0
        self.pax_headers = 0

    @staticmethod
    def pax_records(raw):
        result, position = {}, 0
        while position < len(raw):
            space = raw.find(b' ', position)
            require(space > position and raw[position:space].isdigit(), 'invalid PAX record length')
            length = int(raw[position:space])
            require(length > space-position+1 and position+length <= len(raw), 'invalid PAX boundary')
            entry = raw[space+1:position+length]
            require(entry.endswith(b'\n') and b'=' in entry[:-1], 'invalid PAX record')
            key, value = entry[:-1].split(b'=', 1)
            key, value = key.decode('utf-8'), value.decode('utf-8')
            require(key in {'path', 'linkpath', 'size', 'uid', 'gid', 'mtime'} and
                    key not in result and '\x00' not in value, 'unsupported or repeated PAX key')
            if key in ('size', 'uid', 'gid'):
                require(re.fullmatch(r'0|[1-9][0-9]*', value), 'invalid PAX integer')
            elif key == 'mtime':
                require(math.isfinite(float(value)), 'nonfinite PAX mtime')
            result[key] = value; position += length
        require(result, 'empty PAX metadata header')
        return result

    def finish_payload(self):
        if self.pax_body is not None:
            self.pending_pax = self.pax_records(bytes(self.pax_body)); self.pax_body = None
        self.state = 'header'

    def accept_header(self, raw):
        if raw == bytes(self.BLOCK):
            require(self.pending_pax is None, 'dangling PAX header at tar end')
            self.end_start = self.total-self.BLOCK
            self.state = 'end'
            return
        info = tarfile.TarInfo.frombuf(raw, 'utf-8', 'surrogateescape')
        require(info.type in (tarfile.XHDTYPE, tarfile.REGTYPE, tarfile.AREGTYPE,
                             tarfile.DIRTYPE, tarfile.SYMTYPE, tarfile.LNKTYPE), 'unsupported physical tar member')
        require(type(info.size) is int and info.size >= 0, 'negative physical tar size')
        if info.type == tarfile.XHDTYPE:
            require(self.pending_pax is None and 0 < info.size <= self.PAX_LIMIT and
                    (info.name, info.mode, info.uid, info.gid, info.mtime, info.uname, info.gname, info.linkname) ==
                    ('././@PaxHeader', 0, 0, 0, 0, '', '', ''), 'unsupported PAX header metadata')
            self.pax_body = bytearray(); size = info.size; self.pax_headers += 1
        else:
            size = int((self.pending_pax or {}).get('size', info.size))
            require(info.type in (tarfile.REGTYPE, tarfile.AREGTYPE) or size == 0, 'non-file tar member has payload')
            self.pending_pax = None; self.members += 1
        self.remaining, self.padding = size, (-size) % self.BLOCK
        self.state = 'data' if size else 'pad'
        if not self.remaining and not self.padding:
            self.finish_payload()

    def feed(self, data):
        position = 0
        while position < len(data):
            if self.state == 'end':
                require(not any(data[position:]), 'nonzero trailing tar payload')
                self.total += len(data)-position
                return
            if self.state == 'header':
                count = min(self.BLOCK-len(self.header), len(data)-position)
                self.header.extend(data[position:position+count]); self.total += count; position += count
                if len(self.header) == self.BLOCK:
                    raw = bytes(self.header); self.header.clear(); self.accept_header(raw)
            elif self.state == 'data':
                count = min(self.remaining, len(data)-position)
                if self.pax_body is not None:
                    self.pax_body.extend(data[position:position+count])
                position += count; self.total += count; self.remaining -= count
                if not self.remaining:
                    self.state = 'pad'
                    if not self.padding:
                        self.finish_payload()
            else:
                count = min(self.padding, len(data)-position)
                require(not any(data[position:position+count]), 'nonzero tar member padding')
                position += count; self.total += count; self.padding -= count
                if not self.padding:
                    self.finish_payload()

    def finish(self):
        require(self.state == 'end' and self.end_start is not None, 'incomplete tar termination')
        expected = ((self.end_start+1024+10239)//10240)*10240
        require(self.total == expected and self.total-self.end_start >= 1024,
                'tar end blocks/padding length differs from writer')
        return {'decompressed_tar_bytes': self.total, 'physical_payload_members': self.members,
                'pax_headers': self.pax_headers, 'end_blocks_and_exact_writer_padding_verified': True}


class StrictGzipReader:
    """One bounded gzip member, complete CRC/ISIZE/EOF, feeding independent tar framing."""
    CHUNK = 1024**2
    HEADER = bytes.fromhex('1f8b08000000000004ff')

    def __init__(self, raw):
        self.raw, self.decoder, self.envelope = raw, zlib.decompressobj(31), TarEnvelope()
        self.pending = raw.read(10)
        require(self.pending == self.HEADER, 'unsupported gzip header')
        self.buffer, self.done = bytearray(), False

    def pump(self):
        compressed = self.pending or self.raw.read(self.CHUNK)
        require(compressed, 'truncated gzip member/trailer')
        try:
            data = self.decoder.decompress(compressed, self.CHUNK)
        except zlib.error as error:
            raise ValueError('gzip checksum/length/deflate validation failed') from error
        self.pending = self.decoder.unconsumed_tail
        self.envelope.feed(data); self.buffer.extend(data)
        if self.decoder.eof:
            require(not self.decoder.unused_data and not self.pending and self.raw.read(1) == b'',
                    'additional gzip member or trailing compressed bytes')
            self.done = True

    def read(self, size):
        require(type(size) is int and 0 <= size <= self.CHUNK, 'unbounded gzip read forbidden')
        while len(self.buffer) < size and not self.done:
            self.pump()
        count = min(size, len(self.buffer))
        result = bytes(self.buffer[:count]); del self.buffer[:count]
        return result

    def finish(self):
        while self.read(self.CHUNK):
            pass
        require(self.done and self.decoder.eof and not self.buffer, 'gzip EOF not validated')
        return {'gzip_members': 1, 'gzip_crc_isize_and_physical_eof_verified': True, **self.envelope.finish()}


def readback(path, before, before_ref):
    seen, hashes, first_inode, checked = set(), {}, {}, 0
    with path.open('rb') as raw:
        reader = StrictGzipReader(raw)
        with tarfile.open(fileobj=reader, mode='r|') as tar:
          for member in tar:
            name = member.name.rstrip('/')
            require(name not in seen and not name.startswith('/') and '..' not in Path(name).parts, 'unsafe archive entry')
            require(member.uname == member.gname == '', 'archive owner names must be empty')
            seen.add(name)
            if name == 'preservation/inventory-before.json':
                embedded = before_ref['metadata']
                require(member.isfile() and member.size == embedded['size'] and
                        (member.mode, member.uid, member.gid) == (stat.S_IMODE(embedded['mode']), embedded['uid'], embedded['gid']) and
                        abs(float(member.mtime)-embedded['mtime_ns']/1e9) < 0.000001 and
                        embedded['sha256'] == before_ref['sha256'], 'embedded inventory metadata differs')
                require(hashlib.file_digest(tar.extractfile(member), 'sha256').hexdigest() == before_ref['sha256'], 'embedded inventory bytes differ')
                continue
            row = before['entries'][name]
            require(row['archive_payload'], 'excluded metadata present')
            require((member.mode, member.uid, member.gid) == (stat.S_IMODE(row['mode']), row['uid'], row['gid']) and
                    abs(float(member.mtime)-row['mtime_ns']/1e9) < 0.000001, 'archive metadata differs')
            if row['kind'] == 'file':
                inode = (row['dev'], row['ino'])
                if inode in first_inode:
                    require(member.islnk() and member.linkname == first_inode[inode] and member.linkname in hashes,
                            'archive hardlink topology differs')
                    size, hashed = hashes[member.linkname]
                else:
                    require(member.isfile() and member.size == row['size'], 'false archive hardlink relation/size')
                    first_inode[inode] = name
                    size, hashed = member.size, hashlib.file_digest(tar.extractfile(member), 'sha256').hexdigest()
                    checked += size
                require(size == row['size'] and hashed == row['sha256'], 'archive bytes differ')
                hashes[name] = size, hashed
            elif row['kind'] == 'directory':
                require(member.isdir(), 'archive directory differs')
            else:
                require(member.issym() and member.linkname == row['link_target'], 'archive alias differs')
        envelope = reader.finish()
    require(seen == {name for name, row in before['entries'].items() if row['archive_payload']} |
            {'preservation/inventory-before.json'}, 'archive member set differs')
    require(envelope['physical_payload_members'] == len(seen), 'physical/semantic tar member counts differ')
    return {'members': len(seen), 'regular_bytes_rehashed': checked, **envelope}


def split_archive(path, outputs, limit=PART_LIMIT):
    require(type(limit) is int and 0 < limit <= PART_LIMIT, 'invalid part limit')
    outputs.recheck(); old = outputs.files[path]
    directory = path.parent/'archive-parts-v4'; outputs.mkdir(directory)
    parts, offset = [], 0
    with path.open('rb') as source:
        while offset < old['size']:
            p = directory/('part-%03d.bin' % len(parts)); size = min(limit, old['size']-offset)
            h = hashlib.sha256()
            with outputs.open_new(p) as out:
                remaining = size
                while remaining:
                    block = source.read(min(1024**2, remaining)); require(block, 'truncated archive')
                    h.update(block); out.write(block); remaining -= len(block)
                out.flush(); os.fsync(out.fileno())
            ref = outputs.capture(p, h.hexdigest())
            parts.append({**ref, 'index': len(parts), 'offset': offset, 'bytes': size}); offset += size
        require(source.read(1) == b'', 'archive grew')
    cumulative, total = hashlib.sha256(), 0
    for row in parts:
        h = hashlib.sha256()
        with Path(row['path']).open('rb') as stream:
            while block := stream.read(1024**2):
                h.update(block); cumulative.update(block); total += len(block)
        require(h.hexdigest() == row['sha256'] and Path(row['path']).stat().st_size == row['bytes'] <= limit, 'part changed')
    require(cumulative.hexdigest() == old['sha256'] and total == old['size'], 'split roundtrip differs')
    outputs.recheck()
    return outputs.save(directory/'split-manifest.json', {
        'schema': 'native_conagua_failed_archive_transport_parts_v4', 'whole_archive': {'path': str(path), 'sha256': old['sha256'], 'bytes': old['size']},
        'maximum_part_bytes': limit, 'parts_in_concatenation_order': parts,
        'concatenation_sha256': cumulative.hexdigest(), 'concatenation_bytes': total,
        'original_archive_bytes_and_identity_unchanged': True,
        'reconstruction': 'Concatenate ordered parts without inserted bytes; verify whole SHA256 before reading tar.', **FLAGS})


def run(spec_path, spec_sha):
    watch = Observer(); spec_path = absolute(str(spec_path))
    spec = watch.json({'path': str(spec_path), 'sha256': digest(spec_sha)})
    scope, artifact_claims = terminal_gate(spec, watch)
    destination = absolute(spec['output_directory'])
    roots = {'native/source-and-build': PROJECT, 'native/worker-output': OUTPUT, 'native/runner-attempt': ATTEMPT}
    controls = {p: row['sha256'] for p, row in watch.files.items()}
    controls.update({p: PYTHON_SHA for p in watch.aliases})
    ancestor_rows = destination_guard(destination, roots, controls)
    before = inventory(roots, controls)
    by_path = {Path(row['original_path']): row for row in before['entries'].values()}
    for path, claim in artifact_claims.items():
        row = by_path[path]
        require(row['kind'] == 'file' and row['sha256'] == claim['sha256'] and row['size'] == claim['bytes'] and
                [row[k] for k in ('dev', 'ino', 'mode', 'size', 'mtime_ns', 'ctime_ns')] == claim['stat'], 'recorded artifact bytes/identity changed')
    watch.recheck(); verify_ancestry(ancestor_rows)
    outputs = Outputs(destination, ancestor_rows)
    before_ref = outputs.save(destination/'inventory-before.json', before)
    before_ref = {**before_ref, 'metadata': outputs.files[Path(before_ref['path'])]}
    scope_ref = outputs.save(destination/'preservation-scope.json', scope)
    archive = destination/'whole-native-generation.tar.gz'
    with outputs.open_new(archive) as stream:
        write_archive(archive, before, before_ref, stream)
    archive_ref = outputs.capture(archive)
    checked = readback(archive, before, before_ref)
    outputs.recheck()  # Same archive/sidecars must survive readback callbacks.
    after = inventory(roots, controls)
    require(after == before, 'original file/tree/alias bytes or identities changed')
    after_ref = outputs.save(destination/'inventory-after.json', after)
    split = None
    if outputs.files[archive]['size'] > SPLIT_THRESHOLD:
        split = split_archive(archive, outputs)
        outputs.bytes(destination/'.gitignore', b'/whole-native-generation.tar.gz\n')
    watch.recheck()
    require(inventory(roots, controls) == before, 'originals changed before final publication')
    outputs.recheck()
    manifest = {'schema': 'native_conagua_failed_attempt_preservation_manifest_v4',
        'status': 'failed_attempt_preserved_raw_bytes_and_archive_integrity_verified',
        'archive': {**archive_ref, 'bytes': outputs.files[archive]['size']},
        'inventory_before': before_ref, 'inventory_after': after_ref, 'scope': scope_ref, 'transport_parts': split,
        'request': {'path': str(spec_path), 'sha256': spec_sha}, 'references': spec['references'],
        'counts': dict(collections.Counter(row['kind'] for row in before['entries'].values())), 'readback': checked,
        'git_metadata_nodes_hashed_not_copied': sum(not row['archive_payload'] for row in before['entries'].values()),
        'byte_complete_Git_archive_claimed': False,
        'originals_modified': False, 'compiler_or_proof_invoked': False, 'proof_lock_acquired': False,
        'selected_distribution_or_unrelated_generations_copied': False,
        'scope_limit': 'Finite failed-attempt archival observations, not atomic filesystem snapshot or accepted native build/audit.',
        'original_runner_status': 'command_failed', 'original_outer_exit_code': 1, 'original_phase_error': FAILURE_ERROR, **FAILURE_FLAGS}
    ref = outputs.save(destination/'archive-manifest.json', manifest)
    watch.recheck()
    require(inventory(roots, controls) == before, 'originals changed at publication')
    outputs.recheck()  # Complete retained membership/identity/byte check LAST.
    return ref


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--specification', type=Path, required=True)
    p.add_argument('--specification-sha256', required=True)
    args = p.parse_args()
    print(json.dumps(run(args.specification, args.specification_sha256), sort_keys=True))


if __name__ == '__main__':
    main()
