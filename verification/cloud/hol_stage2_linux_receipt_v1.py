"""Pure full runtime replay over explicitly supplied, externally pinned bytes.

No filesystem, process, resource, compiler, provider or operational imports.
The public entry point validates the root-anchored origin/provider bundle itself;
it never accepts a callback, a caller-approved poststate, or a fake origin flag.

V1 did not persist enough observations for an independent complete replay.
``capture.json`` is an ADDITIVE FUTURE CAPTURE contract, not invented evidence
for V1. It must live outside V1's five-file evidence inventory. Production
readiness, activation and proof acceptance remain false even after consistency
checks. Actual anchor templates stay null until independently supplied.
"""
import hashlib
import json
import math
import re

from hol_stage2_linux_supervisor_v1 import Supervisor, POLICY, owned, table_rows, parse_stat, process, memory
from hol_stage2_linux_runtime_contract_v1 import baseline_gate, postaudit_gate, terminal_gate, mapping_sha
from hol_stage2_linux_audit_v1 import contract_from_bytes, validate_full_state


PROTOCOL_FILES = frozenset((
    'request-digest.txt',
    'baseline-identity.txt', 'baseline-units.txt', 'start.txt', 'baseline-child.txt',
    'admission-identity.txt', 'admission-ack.txt', 'postaudit-ready.txt', 'terminal-fork-ack.txt',
    'terminal-identity.txt', 'terminal-units.txt', 'terminal-ready.txt', 'shutdown.txt',
    'terminal-complete.txt', 'stage2-terminal-child.txt', 'terminal-child-reap-ack.txt',
    'terminal-child-exit.txt', 'stage2-complete.txt', 'stage2-child-reap-ack.txt',
    'stage2-child-exit.txt', 'baseline-complete.txt',
))
EVIDENCE_FILES = frozenset(('request.json', 'admission.json', 'events.jsonl', 'samples.jsonl', 'command.log'))
RUNTIME_MEMBERS = frozenset('runtime/' + name for name in EVIDENCE_FILES | {'receipt.json'}) | \
    frozenset('protocol/' + name for name in PROTOCOL_FILES) | \
    {'capture.json', 'outer-terminal.json', 'audit-contract.json', 'root-activation.json'}
ANCHOR_KEYS = frozenset(('complete_member_hashes', 'request_sha256', 'receipt_sha256',
                         'capture_sha256', 'outer_terminal_sha256', 'activation_sha256'))
INPUT_PHASES = ('initial', 'baseline', 'proof', 'postaudit', 'terminal', 'final')
REQUEST_CHECKS = frozenset(('prelaunch', 'start.txt', 'admission-ack.txt', 'terminal-fork-ack.txt',
                            'shutdown.txt', 'terminal-child-reap-ack.txt', 'stage2-child-reap-ack.txt'))
NATIVE_CHECKS = (REQUEST_CHECKS - {'prelaunch'}) | {'final'}
SNAPSHOT_SCOPE = 'Finite before/after content, identity and inventory observations; not atomic against concurrent write-and-restore.'
FROZEN_SOURCE_PINS = {
    'hol_stage2_linux_supervisor_v1.py': 'd4a5244ff1196fd1b5b44fc85bd76aea910023c8a5f754aaa17430d1c2c8507a',
    'hol_stage2_linux_runtime_contract_v1.py': 'b1dfcb1ed454c135df6362851b354b48ef462a88f58214da18a86608ed526dc3',
    'hol_stage2_linux_runtime_v1.py': '9ebb79d1717f053584e1e4f4d38bb62dc7354457d01bb010ed5a6f438e883c07',
    'hol_stage2_linux_audit_v1.py': '05c869ef5b57381623cf9fcb722cfd121fe6a2b6364fffb14d46ece2f883efad',
}
V1_CAPTURE_GAPS = (
    'controls-v4 immutable request-digest.txt and an adapter/capture successor are required; frozen V1 rejects that extra member',
    'complete enumerated raw process tables and executable before/after observations are not persisted',
    'no complete sample/action/publication replay timeline is persisted',
    'complete live-worker native maps and unchanged mapped-file identity/content frames are not persisted',
    'five later input checks and all full Snapshot files/paths/trees maps are discarded',
    'final raw process table and full protocol-directory membership/identities are omitted',
    'preflight versus runtime-start generation-clock gap is not represented',
    'no separately anchored outer held-zombie/direct-wait/final-table capture exists',
)


class CaptureGap(ValueError):
    """Required observations were never captured; successful markers cannot fill them."""


def require(condition, message):
    if not condition:
        raise ValueError(message)


def closed(value, keys, label):
    require(type(value) is dict and set(value) == set(keys), 'wrong closed ' + label + ' fields')
    return value


def same_json(left, right):
    """Compare JSON values without bool/int/float coercion."""
    if type(left) is not type(right):
        return False
    if type(left) is dict:
        return left.keys() == right.keys() and all(same_json(left[k], right[k]) for k in left)
    if type(left) is list:
        return len(left) == len(right) and all(same_json(a, b) for a, b in zip(left, right))
    return left == right


def sha(raw):
    require(type(raw) is bytes, 'bundle member must be raw bytes')
    return hashlib.sha256(raw).hexdigest()


def digest(value):
    require(type(value) is str and re.fullmatch('[0-9a-f]{64}', value), 'missing/noncanonical external SHA256')
    return value


def natural(value, positive=False):
    require(type(value) is int and value >= (1 if positive else 0), 'invalid natural number')
    return value


def clock(value):
    require(type(value) in (int, float) and math.isfinite(value) and value >= 0, 'invalid monotonic time')
    return value


def _pairs(items):
    result = {}
    for key, value in items:
        require(key not in result, 'duplicate JSON member')
        result[key] = value
    return result


def text(raw):
    require(type(raw) is bytes and raw.endswith(b'\n') and b'\r' not in raw and b'\0' not in raw,
            'incomplete/non-LF byte framing')
    return raw.decode('utf-8')


def decode_json(raw):
    def bad_constant(value):
        raise ValueError('nonfinite JSON number: ' + value)
    def finite_float(value):
        result = float(value)
        require(math.isfinite(result), 'overflow JSON number')
        return result
    return json.loads(text(raw), object_pairs_hook=_pairs, parse_constant=bad_constant, parse_float=finite_float)


def decode_jsonl(raw):
    return [decode_json(line.encode() + b'\n') for line in text(raw)[:-1].split('\n')]


def anchor_template():
    return {'complete_member_hashes': None, 'request_sha256': None, 'receipt_sha256': None,
            'capture_sha256': None, 'outer_terminal_sha256': None, 'activation_sha256': None}


def activation_template():
    return {'schema': 'hol_stage2_root_concrete_activation_v1', 'exact_request_sha256': None,
            'request_digest_file_sha256': None, 'nonce': None, 'run_directory': None,
            'independent_source_review_sha256': None, 'origin_binding_sha256': None,
            'provider_binding_sha256': None, 'generation_clock_sha256': None,
            'scope': 'one_exact_bounded_stage2_runtime_trial', 'activation_authorized': None,
            'proof_acceptance': False, 'full_port_complete': False}


def capture_template():
    return {'schema': 'hol_stage2_linux_additive_runtime_capture_v1',
            'supervisor_process': None, 'supervisor_executable': None,
            'baseline_pid': None, 'preflight_monotonic': None, 'runtime_started_monotonic': None,
            'generation_boot_id_raw': None, 'generation_clock_sha256': None,
            'generation_elapsed_argument': None, 'prelaunch_table': None, 'prelaunch_free_disk_bytes': None,
            'input_observations': None, 'steps': None, 'protocol_final_stats': None, 'request_digest_checks': None,
            'native_checks': None,
            'actual_capture': None, 'activation_authorized': False, 'proof_acceptance': False,
            'full_port_complete': False}


def _anchor_runtime(bundle, anchors):
    closed(anchors, ANCHOR_KEYS, 'runtime anchors')
    require(type(bundle) is dict, 'runtime byte bundle must be a mapping')
    if 'capture.json' not in bundle or 'outer-terminal.json' not in bundle:
        raise CaptureGap('V1 receipt cannot be replayed without additive capture: ' + '; '.join(V1_CAPTURE_GAPS))
    require(set(bundle) == RUNTIME_MEMBERS, 'missing/extra runtime or protocol byte member')
    pins = anchors['complete_member_hashes']
    require(type(pins) is dict and set(pins) == RUNTIME_MEMBERS, 'incomplete external runtime member anchor set')
    for name, raw in bundle.items():
        require(sha(raw) == digest(pins[name]), 'externally pinned runtime bytes changed: ' + name)
    for key, member in (('request_sha256', 'runtime/request.json'), ('receipt_sha256', 'runtime/receipt.json'),
                        ('capture_sha256', 'capture.json'), ('outer_terminal_sha256', 'outer-terminal.json'),
                        ('activation_sha256', 'root-activation.json')):
        require(digest(anchors[key]) == pins[member], 'inconsistent critical external anchor: ' + key)
    require(len({anchors[k] for k in ('receipt_sha256', 'capture_sha256', 'outer_terminal_sha256')}) == 3,
            'outer collection is not a distinct independently anchored record')


def _path(value):
    require(type(value) is str and value.startswith('/') and not any(ord(c) < 32 or ord(c) == 127 for c in value) and
            (value == '/' or all(part and part not in ('.', '..') for part in value[1:].split('/'))),
            'noncanonical absolute identity path')
    return value


def _parents(path):
    parts = _path(path).split('/')[1:]
    return {'/' + '/'.join(parts[:i]) if i else '/' for i in range(len(parts) + 1)}


def _frame(frame):
    closed(frame, ('path', 'dev', 'ino', 'size', 'mtime_ns', 'ctime_ns', 'sha256'), 'executable identity')
    _path(frame['path']); digest(frame['sha256'])
    for key in ('dev', 'ino', 'size', 'mtime_ns', 'ctime_ns'):
        natural(frame[key])
    return frame


def _raw_table(raw):
    closed(raw, ('page_size', 'listed_pids', 'stats'), 'complete raw process table')
    page = natural(raw['page_size'], True)
    require(type(raw['listed_pids']) is list and raw['listed_pids'] == sorted(set(raw['listed_pids'])),
            'invalid complete /proc enumeration')
    require(type(raw['stats']) is list, 'raw stat records must be a list')
    rows = []
    for item in raw['stats']:
        closed(item, ('pid', 'raw'), 'raw process stat')
        natural(item['pid'], True)
        require(type(item['raw']) is str and item['raw'].endswith('\n') and item['raw'].count('\n') == 1,
                'wrong raw proc-stat framing')
        rows.append(_stat(item['raw'], item['pid'], page))
    require([row['pid'] for row in rows] == raw['listed_pids'], 'partial/reordered raw process table')
    table_rows(rows)
    return rows


def _stable_supervisor(rows, expected):
    table = table_rows(rows)
    require(expected['pid'] in table, 'supervisor omitted from complete live process table')
    actual = table[expected['pid']]
    require(all(actual[k] == expected[k] for k in ('pid', 'ppid', 'pgrp', 'session', 'start_ticks')),
            'supervisor lineage changed during trial')
    require(actual['state'] not in ('Z', 'X', 'x'), 'supervisor already exited in live capture')


def _stat(raw, pid, page_size):
    require(type(raw) is str and raw.endswith('\n') and raw.count('\n') == 1 and '\r' not in raw and '\0' not in raw,
            'incomplete/noncanonical single raw process stat record')
    return parse_stat(raw, pid, page_size)


def _resolve_input_path(path, paths, visited):
    pending = _path(path).split('/')[1:]; resolved = []; hops = 0
    visited.add('/')
    require('/' in paths and paths['/'][0][2] == 16384, 'missing captured filesystem root')
    while pending:
        part = pending.pop(0)
        if part in ('', '.'):
            continue
        if part == '..':
            require(resolved, 'alias escapes captured root'); resolved.pop(); continue
        candidate = '/' + '/'.join(resolved + [part])
        require(candidate in paths, 'missing intermediate readlink/ancestor identity')
        visited.add(candidate)
        identity = paths[candidate][0]
        if identity[2] == 40960:
            hops += 1; require(hops <= 40, 'cyclic/excessive captured alias chain')
            target = identity[3]
            if target.startswith('/'):
                resolved = []
            pending = target.split('/') + pending
        else:
            require(not pending or identity[2] == 16384, 'nondirectory captured ancestor')
            resolved.append(part)
    canonical = '/' + '/'.join(resolved)
    require(canonical in paths and paths[canonical][0][2] != 40960, 'missing canonical path identity')
    visited.add(canonical)
    return canonical


def _input_paths(paths, inputs):
    require(type(paths) is dict and paths, 'missing full Snapshot path identities')
    for path, value in paths.items():
        _path(path)
        require(type(value) is list and len(value) == 2, 'wrong Snapshot path identity')
        identity, resolved = value; _path(resolved)
        require(type(identity) is list and len(identity) == 5, 'wrong Snapshot identity shape')
        dev, ino, kind, target, times = identity
        natural(dev); natural(ino); natural(kind)
        require(kind in (16384, 32768, 40960), 'special Snapshot path type')
        require((type(target) is str and target and not any(ord(c) < 32 or ord(c) == 127 for c in target)) if kind == 40960 else target is None,
                'invalid Snapshot symlink target')
        if kind == 16384:
            require(times is None, 'directory Snapshot has file time tuple')
        else:
            require(type(times) is list and len(times) == 3, 'missing Snapshot file identity tuple')
            for number in times:
                natural(number)
    required = set()
    for path in inputs:
        require(path in paths, 'input path absent from Snapshot')
        required |= _parents(path) | _parents(paths[path][1])
    pending = list(required); checked = set()
    while pending:
        path = pending.pop()
        require(path in paths, 'missing lexical/canonical input ancestor')
        visited = set(); resolved = _resolve_input_path(path, paths, visited)
        require(paths[path][1] == resolved, 'claimed canonical path differs from captured readlink identities')
        if paths[path][0][2] != 40960:
            require(same_json(paths[path][0], paths[resolved][0]), 'same canonical file/directory has contradictory identities')
        checked.add(path)
        additions = visited - required
        required |= visited
        pending.extend(additions - checked)
    require(set(paths) == required, 'incomplete/extra complete Snapshot alias/ancestor closure')
    canonical_hashes = {}
    for path, pin in inputs.items():
        resolved = paths[path][1]
        require(paths[resolved][0][2] == 32768, 'input does not resolve to a captured regular file')
        require(resolved not in canonical_hashes or canonical_hashes[resolved] == pin, 'one canonical file has contradictory content hashes')
        canonical_hashes[resolved] = pin
    return paths


def _input_observations(rows, inputs):
    require(type(rows) is list and [r.get('phase') for r in rows] == list(INPUT_PHASES),
            'missing/reordered six complete input observations')
    previous = 0
    first_paths = None
    results = {}
    for row in rows:
        closed(row, ('phase', 'started_monotonic', 'finished_monotonic', 'before', 'after', 'result'), 'input observation')
        start, end = clock(row['started_monotonic']), clock(row['finished_monotonic'])
        require(previous <= start <= end, 'input observations overlap or move backwards')
        previous = end
        require(same_json(row['before'], row['after']), 'input bytes/path identities changed across observation')
        state = closed(row['before'], ('files', 'paths', 'trees'), 'Snapshot raw maps')
        require(same_json(state['files'], inputs) and state['trees'] == {}, 'wrong complete runtime input files/tree scope')
        paths = _input_paths(state['paths'], inputs)
        if first_paths is None:
            first_paths = paths
        require(same_json(paths, first_paths), 'runtime input identity/alias changed between gates')
        terminal = {'files_sha256': mapping_sha(state['files']), 'paths_sha256': mapping_sha(paths),
                    'trees_sha256': mapping_sha({}), 'file_count': len(inputs), 'path_count': len(paths),
                    'tree_count': 0, 'scope': SNAPSHOT_SCOPE}
        result = {'input_map_sha256': mapping_sha(inputs), 'terminal_observations': terminal}
        require(same_json(row['result'], result), 'input summary does not match complete supplied raw observations')
        results[row['phase']] = row
    return results


def _activation(raw, binding, origin):
    descriptor = closed(binding['root_concrete_activation'], ('path', 'sha256'), 'concrete root activation descriptor')
    path = _path(descriptor['path'])
    require(path not in origin['inputs'] and descriptor['sha256'] == sha(raw), 'activation overwrites an authenticated input or has wrong bytes')
    require(not any(path == root or path.startswith(root + '/') for root in (binding['run_directory'], binding['evidence_directory'])),
            'activation path overlaps a closed runtime output directory')
    expected = activation_template()
    for key in ('exact_request_sha256', 'request_digest_file_sha256', 'nonce', 'run_directory',
                'origin_binding_sha256', 'provider_binding_sha256', 'generation_clock_sha256'):
        expected[key] = origin[key]
    expected['independent_source_review_sha256'] = binding['independent_source_review']['sha256']
    expected['activation_authorized'] = True
    require(same_json(decode_json(raw), expected), 'root activation does not bind the exact completed request and prerequisites')
    return {**origin['inputs'], path: descriptor['sha256']}


def _binding(request, origin, contract, activation_bytes):
    closed(request, ('binding_sha256', 'binding', 'policy', 'input_observations', 'proof_acceptance', 'full_port_complete'), 'V1 request')
    require(same_json(request['policy'], POLICY) and request['proof_acceptance'] is False and request['full_port_complete'] is False,
            'request policy/scope differs')
    binding = request['binding']
    closed(binding, ('schema', 'cwd', 'run_directory', 'evidence_directory', 'command', 'environment', 'inputs',
                     'runtime_executable', 'nonce', 'request_digest', 'generation_started_monotonic',
                     'baseline_state', 'baseline_units', 'load_units', 'audit_contract_path',
                     'actual_origin_binding', 'actual_provider_binding', 'independent_source_review',
                     'root_concrete_activation', 'full_port_complete', 'proof_acceptance'), 'V1 runtime binding')
    require(binding['schema'] == 'hol_stage2_linux_runtime_binding_v1' and
            request['binding_sha256'] == mapping_sha(binding), 'wrong runtime binding identity')
    require(binding['proof_acceptance'] is False and binding['full_port_complete'] is False, 'runtime binding overclaims scope')
    for key in ('baseline_state', 'baseline_units', 'load_units', 'runtime_executable', 'environment', 'command', 'cwd', 'run_directory', 'nonce', 'request_digest', 'generation_started_monotonic'):
        require(same_json(binding[key], origin[key]), 'runtime request differs from typed root/provider binding: ' + key)
    require(same_json(binding['inputs'], _activation(activation_bytes, binding, origin)), 'runtime input closure does not extend provider inputs by exactly the later root activation')
    validate_full_state(binding['baseline_state'])
    require(mapping_sha(binding['baseline_state']) == origin['baseline_state_sha256'], 'derived baseline state digest differs')
    require(binding['load_units'] == contract['exact_load_order'], 'wrong frozen ordered35 loads')
    for role in ('origin', 'provider'):
        require(binding['actual_' + role + '_binding'] == {
            'path': origin[role + '_binding_path'], 'sha256': origin[role + '_binding_sha256']}, 'wrong authenticated binding descriptor')
    for key in ('actual_origin_binding', 'actual_provider_binding', 'independent_source_review', 'root_concrete_activation'):
        item = closed(binding[key], ('path', 'sha256'), 'concrete prerequisite')
        require(binding['inputs'].get(_path(item['path'])) == digest(item['sha256']), 'unbound concrete prerequisite bytes')
    for path, value in binding['inputs'].items():
        _path(path); digest(value)
    for name, expected in FROZEN_SOURCE_PINS.items():
        matches = [p for p in origin['source_pins'] if p.rsplit('/', 1)[-1] == name]
        require(len(matches) == 1 and origin['source_pins'][matches[0]] == expected and
                binding['inputs'].get(matches[0]) == expected, 'frozen V1 source pin changed: ' + name)
    for key in ('cwd', 'run_directory', 'evidence_directory', 'audit_contract_path'):
        _path(binding[key])
    run, evidence = binding['run_directory'], binding['evidence_directory']
    require(run not in _parents(evidence) and evidence not in _parents(run), 'run/evidence directory overlap')
    _frame(binding['runtime_executable']); digest(binding['nonce']); digest(binding['request_digest'])
    clock(binding['generation_started_monotonic'])
    return binding


def _protocol_lines(bundle, name):
    return text(bundle['protocol/' + name])[:-1].split('\n')


def _protocol_complete(bundle, binding, roles):
    nonce, request = binding['nonce'], binding['request_digest']
    require(_protocol_lines(bundle, 'request-digest.txt') == [nonce, request], 'wrong immutable nonce-bound request digest')
    def identity(name, label, role):
        item = roles[role]
        require(_protocol_lines(bundle, name) == [label, str(item['pid']), str(item['ppid']), nonce, request],
                'wrong complete protocol identity: ' + name)
    for name, label, role in (
        ('baseline-identity.txt', 'baseline', 'baseline'), ('admission-identity.txt', 'admission', 'proof'),
        ('postaudit-ready.txt', 'postaudit-ready', 'proof'), ('terminal-identity.txt', 'terminal', 'terminal'),
        ('terminal-ready.txt', 'terminal-ready', 'terminal'), ('terminal-complete.txt', 'terminal-complete', 'terminal'),
        ('stage2-complete.txt', 'stage2-complete', 'proof'), ('baseline-complete.txt', 'baseline-complete', 'baseline')):
        identity(name, label, role)
    for name, role in (('baseline-child.txt', 'proof'), ('stage2-terminal-child.txt', 'terminal')):
        require(_protocol_lines(bundle, name) == [str(roles[role]['pid']), nonce, request], 'wrong exact announced child')
    for name, role in (('terminal-child-exit.txt', 'terminal'), ('stage2-child-exit.txt', 'proof')):
        require(_protocol_lines(bundle, name) == [str(roles[role]['pid']), 'exit=0', nonce, request], 'wrong actual parent wait report')


def _protocol_stats(stats, bundle):
    require(type(stats) is dict and set(stats) == PROTOCOL_FILES, 'incomplete final protocol file identity set')
    seen = set()
    for name, row in stats.items():
        closed(row, ('before', 'after', 'sha256'), 'final protocol identity')
        require(row['before'] == row['after'] and row['sha256'] == sha(bundle['protocol/' + name]), 'protocol file changed')
        value = closed(row['before'], ('dev', 'ino', 'mode', 'nlink', 'size', 'mtime_ns', 'ctime_ns'), 'protocol stat')
        for number in value.values():
            natural(number)
        require(value['mode'] & 61440 == 32768 and value['nlink'] == 1 and
                value['size'] == len(bundle['protocol/' + name]), 'nonregular/hardlinked/false-size protocol file')
        key = value['dev'], value['ino']
        require(key not in seen, 'aliased protocol evidence files')
        seen.add(key)


def _request_checks(capture, bundle, binding):
    checks = capture['request_digest_checks']
    require(type(checks) is dict and set(checks) == REQUEST_CHECKS, 'missing request-digest rich-stat check before an ACK')
    path = binding['run_directory'] + '/request-digest.txt'
    expected = sha(bundle['protocol/request-digest.txt'])
    final_stat = capture['protocol_final_stats']['request-digest.txt']['after']
    for name, row in checks.items():
        closed(row, ('path', 'canonical_path', 'before', 'after', 'sha256', 'started_monotonic', 'finished_monotonic'), 'request-digest check')
        require(row['path'] == row['canonical_path'] == path and row['sha256'] == expected,
                'request-digest path alias or payload changed')
        require(row['before'] == row['after'] == final_stat, 'request-digest inode/metadata changed during runtime')
        value = closed(row['before'], ('dev', 'ino', 'mode', 'nlink', 'size', 'mtime_ns', 'ctime_ns'), 'request-digest rich stat')
        for number in value.values():
            natural(number)
        require(value['mode'] & 61440 == 32768 and value['mode'] & 146 == 0 and value['nlink'] == 1 and
                value['size'] == len(bundle['protocol/request-digest.txt']), 'request-digest is not readonly regular single-link exact bytes')
        start, end = clock(row['started_monotonic']), clock(row['finished_monotonic'])
        require(binding['generation_started_monotonic'] <= start <= end, 'invalid request-digest read interval')
    require(checks['prelaunch']['finished_monotonic'] <= capture['runtime_started_monotonic'], 'request digest first checked after launch')
    return checks


def _membership(observed, seen, written, bundle):
    require(type(observed) is dict and set(seen) <= set(observed) <= PROTOCOL_FILES,
            'protocol directory member vanished or unknown member appeared')
    allowed = {'request-digest.txt', 'baseline-identity.txt', 'baseline-units.txt'} | set(written)
    stages = (
        ('start.txt', ('baseline-child.txt', 'admission-identity.txt')),
        ('admission-ack.txt', ('postaudit-ready.txt',)),
        ('terminal-fork-ack.txt', ('terminal-identity.txt', 'terminal-units.txt', 'terminal-ready.txt', 'stage2-terminal-child.txt')),
        ('shutdown.txt', ('terminal-complete.txt',)),
        ('terminal-child-reap-ack.txt', ('terminal-child-exit.txt', 'stage2-complete.txt')),
        ('stage2-child-reap-ack.txt', ('stage2-child-exit.txt', 'baseline-complete.txt')),
    )
    for trigger, names in stages:
        if trigger in written:
            allowed.update(names)
    require(set(observed) <= allowed, 'protocol output preceded its authorized phase')
    for name, value in observed.items():
        require(value == sha(bundle['protocol/' + name]), 'protocol membership hash differs from pinned bytes')
    return dict(observed)


def _prefix(log, size):
    natural(size, True)
    require(size <= len(log), 'log prefix length exceeds raw log')
    return text(log[:size])


def _maps(raw_hex, page_size):
    """Parse complete Linux maps bytes; ELF backing identities, not SONAME guesses."""
    require(type(raw_hex) is str and re.fullmatch('(?:[0-9a-f]{2})+', raw_hex), 'missing/noncanonical raw maps bytes')
    raw = bytes.fromhex(raw_hex)
    rows = []; previous = 0
    for line in text(raw)[:-1].split('\n'):
        match = re.fullmatch(r'([0-9a-f]+)-([0-9a-f]+) ([r-][w-][x-][ps]) ([0-9a-f]+) ([0-9a-f]+):([0-9a-f]+) ([0-9]+)(?: +(.*))?', line)
        require(match is not None, 'malformed/incomplete raw maps line')
        lo, hi, perms, offset, major, minor, inode, path = match.groups()
        lo, hi, offset, major, minor, inode = int(lo, 16), int(hi, 16), int(offset, 16), int(major, 16), int(minor, 16), int(inode)
        require(previous <= lo < hi <= 2 ** 64 and lo % page_size == hi % page_size == offset % page_size == 0,
                'overlapping/reordered/unaligned process maps')
        previous = hi
        if inode:
            _path(path)
            require(not path.endswith(' (deleted)') and '\\' not in path, 'deleted/escaped native mapping identity')
        else:
            require(major == minor == offset == 0, 'anonymous mapping has file identity/offset')
            require(not path or path.startswith('[') and path.endswith(']'), 'unclassified zero-inode mapping')
            if 'x' in perms:
                require(path in ('[vdso]', '[vsyscall]'), 'unapproved anonymous executable mapping')
        rows.append({'start': lo, 'end': hi, 'permissions': perms, 'offset': offset,
                     'major': major, 'minor': minor, 'ino': inode, 'path': path})
    return rows


def _native_check(capture, name, expected_files, live_rows, started, earliest, now, page_size):
    checks = capture['native_checks']
    require(type(checks) is dict and set(checks) == NATIVE_CHECKS, 'missing complete native mapping attestation at an ACK/final gate')
    row = closed(checks[name], ('started_monotonic', 'finished_monotonic', 'processes'), 'native mapping check')
    begin, end = clock(row['started_monotonic']), clock(row['finished_monotonic'])
    require(started + earliest <= begin <= end <= started + now, 'native mapping observations stale or incomplete before gate')
    require(type(expected_files) is dict and expected_files, 'missing typed native runtime closure')
    expected_keys = ('sha256', 'dev', 'ino', 'mode', 'nlink', 'size', 'mtime_ns', 'ctime_ns', 'elf_needed', 'soname', 'root_kind')
    for path, value in expected_files.items():
        _path(path); closed(value, expected_keys, 'authenticated runtime native file')
        digest(value['sha256'])
        for key in ('dev', 'ino', 'mode', 'nlink', 'size', 'mtime_ns', 'ctime_ns'):
            natural(value[key], key in ('ino', 'nlink'))
        require(value['mode'] & 61440 == 32768 and value['nlink'] == 1, 'native provider is not a regular single-link file')
        require(type(value['elf_needed']) is list and all(type(v) is str for v in value['elf_needed']) and
                len(value['elf_needed']) == len(set(value['elf_needed'])), 'invalid parsed native dependencies')
        require(value['soname'] is None or type(value['soname']) is str, 'invalid parsed native SONAME')
        require(type(value['root_kind']) is str and value['root_kind'], 'missing native reachability classification')
    live = {r['pid']: r for r in live_rows if r['state'] != 'Z'}
    require(type(row['processes']) is list and [r.get('pid') for r in row['processes']] == sorted(live),
            'missing/extra/reordered live worker native maps')
    for observation in row['processes']:
        closed(observation, ('pid', 'start_ticks', 'stat_before', 'stat_after', 'maps_before_hex', 'maps_after_hex', 'files'), 'worker native observation')
        pid = natural(observation['pid'], True); natural(observation['start_ticks'], True)
        require(observation['start_ticks'] == live[pid]['start_ticks'], 'native maps belong to reused PID')
        for key in ('stat_before', 'stat_after'):
            actual = _stat(observation[key], pid, page_size)
            require(actual['state'] not in ('Z', 'X', 'x') and all(actual[k] == live[pid][k] for k in ('pid', 'start_ticks', 'ppid', 'pgrp', 'session')),
                    'native maps captured across process identity/lineage change')
        require(observation['maps_before_hex'] == observation['maps_after_hex'], 'native maps changed across observation')
        mappings = _maps(observation['maps_before_hex'], page_size)
        bypath = {}
        for mapping in mappings:
            if mapping['ino']:
                bypath.setdefault(mapping['path'], []).append(mapping)
        require(set(bypath) == set(expected_files), 'actual native mapping selection differs from exact reachable provider files')
        files = observation['files']
        require(type(files) is dict and set(files) == set(expected_files), 'incomplete mapped-file stat/content observations')
        for path, expected in expected_files.items():
            frame = closed(files[path], ('path', 'canonical_path', 'before', 'after', 'sha256'), 'mapped native file frame')
            require(frame['path'] == frame['canonical_path'] == path and frame['sha256'] == expected['sha256'], 'mapped native alias or bytes changed')
            identity = {k: expected[k] for k in ('dev', 'ino', 'mode', 'nlink', 'size', 'mtime_ns', 'ctime_ns')}
            require(same_json(frame['before'], identity) and same_json(frame['after'], identity), 'mapped native file identity/metadata changed')
            dev = expected['dev']; major = (dev >> 8) & 0xfff | (dev >> 32) & 0xfffff000
            minor = dev & 0xff | (dev >> 12) & 0xffffff00
            require(all(m['ino'] == expected['ino'] and m['major'] == major and m['minor'] == minor for m in bypath[path]),
                    'raw maps device/inode do not select authenticated native file')
            require(any('x' in m['permissions'] for m in bypath[path]), 'native provider has no executable mapping')
    return row


def _replay_success(bundle, request, binding, capture, observations, contract_bytes, native_files):
    """Internal deterministic replay; fictional tests may exercise this helper.

    This is not the public consumer: it assumes the public root/provider byte
    validator has already supplied ``binding``. It grants no readiness.
    """
    closed(capture, capture_template(), 'additive capture')
    require(capture['schema'] == 'hol_stage2_linux_additive_runtime_capture_v1' and
            capture['actual_capture'] is True and capture['activation_authorized'] is False and
            capture['proof_acceptance'] is False and capture['full_port_complete'] is False, 'wrong capture scope')
    supervisor = capture['supervisor_process']; process(supervisor)
    require(supervisor['start_ticks'] > 0, 'missing supervisor birth identity')
    _frame(capture['supervisor_executable'])
    require(type(capture['generation_boot_id_raw']) is str and
            re.fullmatch('[0-9a-f]{8}(?:-[0-9a-f]{4}){3}-[0-9a-f]{12}\n', capture['generation_boot_id_raw']), 'missing actual runtime boot identity bytes')
    digest(capture['generation_clock_sha256'])
    preflight = clock(capture['preflight_monotonic']); started = clock(capture['runtime_started_monotonic'])
    generation = clock(capture['generation_elapsed_argument'])
    require(binding['generation_started_monotonic'] <= preflight <= started and
            generation == preflight - binding['generation_started_monotonic'], 'wrong captured generation clock arguments')
    admission = decode_json(bundle['runtime/admission.json'])
    prelaunch = _raw_table(capture['prelaunch_table']); _stable_supervisor(prelaunch, supervisor)
    page_size = capture['prelaunch_table']['page_size']
    require(page_size & (page_size - 1) == 0, 'non-power-of-two process page size')
    require(not any(r['ppid'] == supervisor['pid'] for r in prelaunch), 'preexisting supervisor child at launch')
    require(capture['baseline_pid'] not in table_rows(prelaunch), 'baseline PID existed before its launch')
    require(observations['initial']['finished_monotonic'] <= preflight, 'initial input check was not prelaunch')
    require(observations['initial']['started_monotonic'] >= binding['generation_started_monotonic'],
            'initial input observation predates this generation')
    require(same_json(request['input_observations'], observations['initial']['result']), 'request initial input observations differ')
    require(_protocol_lines(bundle, 'request-digest.txt') == [binding['nonce'], binding['request_digest']],
            'prelaunch request digest file differs from exact authenticated request')
    request_checks = _request_checks(capture, bundle, binding)
    engine = Supervisor(supervisor['pid'], capture['baseline_pid'], binding['runtime_executable'],
                        binding['nonce'], binding['request_digest'], generation, admission, capture['prelaunch_free_disk_bytes'])
    expected_samples = []; expected_journal = []; cursor = 0; seen = {}; written = set()
    validations = {}; final = None; previous_time = 0; prefix_size = 0; input_boundary = started
    counts = {}; zombie_roles = []; reaped_roles = []
    steps = capture['steps']; require(type(steps) is list and steps, 'missing replay timeline')
    log = bundle['runtime/command.log']
    common = {'index', 'operation', 'elapsed_seconds', 'protocol_members'}
    extras = {
        'sample': {'table', 'executables', 'memory', 'free_disk_bytes'},
        'baseline_ack': {'write_elapsed_seconds', 'log_prefix_bytes'},
        'proof_ack': {'write_elapsed_seconds', 'log_prefix_bytes'},
        'postaudit': {'write_elapsed_seconds', 'log_prefix_bytes'},
        'terminal_ack': {'write_elapsed_seconds', 'log_prefix_bytes'},
        'zombie': {'role', 'write_elapsed_seconds'}, 'reaped': {'role'},
        'baseline_wait': {'wait'}, 'finish': {'table', 'memory', 'free_disk_bytes'},
    }
    for index, step in enumerate(steps):
        require(type(step) is dict and step.get('operation') in extras, 'unknown capture operation')
        operation = step['operation']; closed(step, common | extras[operation], 'timeline ' + operation)
        require(step['index'] == index and type(step['index']) is int and final is None, 'reordered/trailing capture step')
        now = clock(step['elapsed_seconds']); require(now >= previous_time, 'replay time moved backwards')
        require(started + now - binding['generation_started_monotonic'] <= POLICY['generation_seconds'] and now <= POLICY['runtime_seconds'],
                'actual captured runtime/generation budget exceeded')
        seen = _membership(step['protocol_members'], seen, written, bundle)
        require('request-digest.txt' in seen, 'immutable request digest was absent at runtime observation')
        counts[operation] = counts.get(operation, 0) + 1
        intent = None
        if operation == 'sample':
            require(step['table']['page_size'] == page_size, 'process page size changed during runtime')
            rows = _raw_table(step['table']); _stable_supervisor(rows, supervisor)
            subset = owned(table_rows(rows), supervisor['pid'], engine.known)
            images = {}; image_rows = step['executables']
            require(type(image_rows) is list, 'missing executable observation list')
            for item in image_rows:
                closed(item, ('pid', 'start_ticks', 'before', 'after', 'stat_after'), 'sample executable observation')
                pid = natural(item['pid'], True)
                require(pid in subset and pid not in images and subset[pid]['state'] != 'Z' and
                        item['start_ticks'] == subset[pid]['start_ticks'], 'unbound executable observation')
                require(_frame(item['before']) == _frame(item['after']) == binding['runtime_executable'], 'executable bytes/identity changed')
                after = _stat(item['stat_after'], pid, step['table']['page_size'])
                require(all(after[k] == subset[pid][k] for k in ('pid', 'start_ticks', 'ppid', 'pgrp', 'session')), 'unstable executable process identity')
                images[pid] = item['after']
            require(set(images) == {pid for pid, row in subset.items() if row['state'] != 'Z'}, 'incomplete executable observations')
            expected_samples.append(engine.observe(rows, images, step['memory'], step['free_disk_bytes'], now))
        elif operation in ('baseline_ack', 'proof_ack', 'postaudit', 'terminal_ack'):
            size = natural(step['log_prefix_bytes'], True); require(size >= prefix_size, 'log prefix moved backwards')
            prefix_size = size; prefix = _prefix(log, size)
            phase = {'baseline_ack': 'baseline', 'proof_ack': 'proof', 'postaudit': 'postaudit', 'terminal_ack': 'terminal'}[operation]
            observation = observations[phase]
            require(input_boundary <= observation['started_monotonic'] <= observation['finished_monotonic'] <= started + now,
                    'ACK input reauthentication is stale or incomplete')
            required_files = {
                'baseline_ack': {'baseline-identity.txt', 'baseline-units.txt'},
                'proof_ack': {'admission-identity.txt', 'baseline-child.txt'},
                'postaudit': {'postaudit-ready.txt'},
                'terminal_ack': {'terminal-identity.txt', 'terminal-units.txt', 'terminal-ready.txt', 'stage2-terminal-child.txt'},
            }[operation]
            require(required_files <= set(seen), 'ACK source identity/registry files were not yet observed')
            if operation == 'baseline_ack':
                validation = baseline_gate(prefix, binding['baseline_state'], text(bundle['protocol/baseline-units.txt']), binding['baseline_units'])
                validations['baseline'] = validation
                intent = engine.acknowledge('baseline', _protocol_lines(bundle, 'baseline-identity.txt'), validation['validation_sha256'], now)
            elif operation == 'proof_ack':
                require('DYNAMIC RESTORE STAGE2' not in prefix and 'CLOUD_STAGE2_ADMITTED' not in prefix,
                        'mathematical audit/admitted output before proof ACK')
                intent = engine.acknowledge('proof', _protocol_lines(bundle, 'admission-identity.txt'), mapping_sha(observation['result']), now)
            elif operation == 'postaudit':
                validation = postaudit_gate(prefix, contract_bytes, validations['baseline']['state'])
                validations['postaudit'] = validation
                intent = engine.audited(validation['validation_sha256'], _protocol_lines(bundle, 'postaudit-ready.txt'), now)
            else:
                require(size == len(log), 'unconsumed log suffix after terminal audit snapshot')
                validation = terminal_gate(prefix, contract_bytes, validations['baseline']['state'], validations['postaudit']['state'],
                                           text(bundle['protocol/terminal-units.txt']), binding['baseline_units'], binding['load_units'])
                validations['terminal'] = validation
                intent = engine.acknowledge('terminal', _protocol_lines(bundle, 'terminal-ready.txt'), validation['validation_sha256'], now)
        elif operation == 'zombie':
            role = step['role']; require(role in ('terminal', 'proof', 'baseline'), 'unknown zombie role')
            require({'terminal': 'terminal-complete.txt', 'proof': 'stage2-complete.txt', 'baseline': 'baseline-complete.txt'}[role] in seen,
                    'process success boundary file missing before OS zombie collection')
            zombie_roles.append(role); intent = engine.zombie(role)
            require(role != 'baseline' or step['write_elapsed_seconds'] is None, 'baseline zombie has fictitious reap ACK')
        elif operation == 'reaped':
            role = step['role']; require(role in ('terminal', 'proof'), 'unknown nested reap role')
            reaped_roles.append(role)
            name = 'terminal-child-exit.txt' if role == 'terminal' else 'stage2-child-exit.txt'
            require(name in seen, 'nested parent report not observed')
            engine.reaped_child(role, _protocol_lines(bundle, name), list(engine.last_table.values()))
        elif operation == 'baseline_wait':
            wait = closed(step['wait'], ('pid', 'start_ticks', 'wait_status', 'exit_code'), 'direct baseline OS wait')
            for key in ('pid', 'start_ticks'):
                natural(wait[key], True)
            for key in ('wait_status', 'exit_code'):
                natural(wait[key])
            require(wait == {'pid': engine.roles['baseline']['pid'], 'start_ticks': engine.roles['baseline']['start_ticks'],
                             'wait_status': 0, 'exit_code': 0}, 'wrong independently captured baseline wait identity/status')
            engine.baseline_wait(wait['pid'], wait['exit_code'])
            input_boundary = started + now
        else:
            require(index == len(steps) - 1, 'finish is not the last capture action')
            require(step['table']['page_size'] == page_size, 'final process page size changed')
            rows = _raw_table(step['table']); _stable_supervisor(rows, supervisor)
            require(input_boundary <= observations['final']['started_monotonic'] <= observations['final']['finished_monotonic'] <= started + now,
                    'finish before fresh final input check')
            final = engine.finish(rows, step['memory'], step['free_disk_bytes'], now)
            _native_check(capture, 'final', native_files, [], started, previous_time, now, step['table']['page_size'])
        expected_journal.extend(engine.events[cursor:]); cursor = len(engine.events)
        previous_time = now
        if intent is not None:
            published = clock(step['write_elapsed_seconds'])
            require(now <= published <= engine.samples[-1]['elapsed_seconds'] + POLICY['sampling_seconds'], 'protocol publication used stale sample')
            path = intent['path']; require(path not in seen and path not in written, 'protocol ACK was already present')
            _native_check(capture, path, native_files, list(engine.last_table.values()), started,
                          engine.samples[-1]['elapsed_seconds'], now, capture['prelaunch_table']['page_size'])
            check = request_checks[path]
            require(started + engine.samples[-1]['elapsed_seconds'] <= check['started_monotonic'] <=
                    check['finished_monotonic'] <= started + now, 'request-digest was not freshly rechecked before ACK')
            require(_protocol_lines(bundle, path) == intent['lines'], 'ACK bytes differ from authenticated frozen FSM intent')
            expected_journal.append({'host_action': 'exclusive_protocol_write_fsynced', 'path': path,
                                     'event_sequence': intent['sequence'], 'elapsed_seconds': published})
            written.add(path); seen[path] = sha(bundle['protocol/' + path]); previous_time = published
            if operation in ('baseline_ack', 'proof_ack', 'postaudit', 'terminal_ack'):
                input_boundary = started + published
    require(final is not None and counts == {'sample': len(expected_samples), 'baseline_ack': 1, 'proof_ack': 1,
            'postaudit': 1, 'terminal_ack': 1, 'zombie': 3, 'reaped': 2, 'baseline_wait': 1, 'finish': 1},
            'missing/duplicate full replay phase')
    require(zombie_roles == ['terminal', 'proof', 'baseline'] and reaped_roles == ['terminal', 'proof'], 'wrong terminal collection order')
    require(set(seen) == PROTOCOL_FILES and seen == {n: sha(bundle['protocol/' + n]) for n in PROTOCOL_FILES}, 'incomplete final protocol membership')
    require(same_json(decode_jsonl(bundle['runtime/samples.jsonl']), expected_samples), 'raw samples do not equal all replayed owned-union samples')
    require(same_json(decode_jsonl(bundle['runtime/events.jsonl']), expected_journal), 'missing/reordered/extra event or host publication journal entry')
    _protocol_complete(bundle, binding, engine.roles); _protocol_stats(capture['protocol_final_stats'], bundle)
    admitted = '\t'.join(('CLOUD_STAGE2_ADMITTED', str(engine.roles['proof']['pid']), binding['nonce'], binding['request_digest']))
    all_lines = text(log)[:-1].split('\n')
    require([line for line in all_lines if 'CLOUD_STAGE2_ADMITTED' in line] == [admitted],
            'missing/duplicate/malformed exact proof admission log marker')
    require(text(log).index(admitted + '\n') < text(log).index('[DYNAMIC RESTORE STAGE2 BEFORE AXIOM] 0 '),
            'mathematical prestate preceded admission success marker')
    final.update(baseline_validation=validations['baseline'], postaudit_validation=validations['postaudit'],
                 terminal_validation=validations['terminal'], binding_sha256=request['binding_sha256'],
                 evidence_files={name: sha(bundle['runtime/' + name]) for name in EVIDENCE_FILES})
    require(same_json(decode_json(bundle['runtime/receipt.json']), final), 'closed V1 receipt differs from full independent replay')
    return engine, final


def _outer(raw, capture, engine, runtime_anchors, binding):
    row = closed(decode_json(raw), ('schema', 'supervisor_pid', 'supervisor_start_ticks', 'supervisor_executable',
        'parent_process', 'held_supervisor_stat', 'page_size', 'waited_pid', 'wait_status', 'exit_code',
        'receipt_sha256', 'capture_sha256', 'collected_monotonic', 'final_table', 'final_memory',
        'final_free_disk_bytes', 'generation_boot_id_raw', 'generation_clock_sha256', 'proof_acceptance', 'full_port_complete'), 'distinct outer terminal capture')
    require(row['schema'] == 'hol_stage2_linux_outer_terminal_capture_v1' and row['proof_acceptance'] is False and
            row['full_port_complete'] is False, 'wrong outer collection scope')
    require(row['generation_boot_id_raw'] == capture['generation_boot_id_raw'] and
            row['generation_clock_sha256'] == capture['generation_clock_sha256'], 'outer collection changed boot or generation clock domain')
    for key in ('supervisor_pid', 'supervisor_start_ticks', 'waited_pid', 'page_size'):
        natural(row[key], True)
    for key in ('wait_status', 'exit_code'):
        natural(row[key])
    supervisor = capture['supervisor_process']; parent = row['parent_process']; process(parent)
    require(row['supervisor_pid'] == row['waited_pid'] == supervisor['pid'] and
            row['supervisor_start_ticks'] == supervisor['start_ticks'] and parent['pid'] == supervisor['ppid'] and
            parent['start_ticks'] > 0 and same_json(row['supervisor_executable'], capture['supervisor_executable']), 'outer collector lineage differs')
    zombie = _stat(row['held_supervisor_stat'], supervisor['pid'], natural(row['page_size'], True))
    require(row['page_size'] == row['final_table']['page_size'] == capture['prelaunch_table']['page_size'],
            'outer process page size differs from runtime capture')
    require(all(zombie[k] == supervisor[k] for k in ('pid', 'start_ticks', 'ppid', 'pgrp', 'session')) and
            zombie['ppid'] == parent['pid'] and
            zombie['state'] == 'Z' and zombie['wait_status'] == row['wait_status'] == row['exit_code'] == 0,
            'outer actual supervisor zombie/wait is not exact exit zero')
    require(row['receipt_sha256'] == runtime_anchors['receipt_sha256'] and row['capture_sha256'] == runtime_anchors['capture_sha256'],
            'outer wait does not bind the exact inner receipt/capture')
    collected = clock(row['collected_monotonic']); started = capture['runtime_started_monotonic']
    require(started + engine.elapsed <= collected and collected - started <= POLICY['runtime_seconds'] and
            collected - binding['generation_started_monotonic'] <= POLICY['generation_seconds'], 'outer collection exceeded actual global budget')
    rows = _raw_table(row['final_table']); _stable_supervisor(rows, parent)
    known = dict(engine.known); known[supervisor['pid']] = supervisor['start_ticks']
    require(not owned(table_rows(rows), parent['pid'], known), 'outer collection left supervisor/workers/adopted children alive')
    require(memory(row['final_memory'], engine.admission_memory) >= POLICY['reserve_bytes'] and natural(row['final_free_disk_bytes']) >= POLICY['disk_floor_bytes'],
            'outer final resource floor violation')
    return row


def _generation_capture(capture, origin, observations):
    require(capture['generation_boot_id_raw'] == origin['generation_boot_id'] + '\n' and
            capture['generation_clock_sha256'] == origin['generation_clock_sha256'], 'runtime capture is detached from the authenticated full generation clock')
    require(observations['initial']['started_monotonic'] >= clock(origin['generation_binding_finished_monotonic']),
            'runtime input observations precede completed build/provider/observer jobs')


def _provider_identity_boundary(origin, observations):
    late = {origin['origin_binding_path'], origin['provider_binding_path'], origin['request_digest_path']}
    early_inputs = {path: pin for path, pin in origin['inputs'].items() if path not in late}
    expected = _input_paths(origin['artifact_input_path_identities'], early_inputs)
    initial = observations['initial']['before']['paths']
    require(set(expected) <= set(initial) and all(same_json(initial[path], row) for path, row in expected.items()),
            'provider artifact identity/alias changed before initial runtime observation')


def consume_runtime(runtime_bundle, runtime_anchors, provider_bundle, provider_anchors):
    """Public byte-only consumer. Missing real origin/capture anchors refuse.

    The origin/provider validator is invoked directly, never substituted by a
    callback. Production-positive tests require real externally root-anchored
    origin bytes; fictional tests exercise only the internal replay machinery.
    """
    _anchor_runtime(runtime_bundle, runtime_anchors)
    from hol_stage2_linux_binding_v1 import validate_binding_bundle
    origin = validate_binding_bundle(provider_bundle, provider_anchors)
    require(origin['proof_acceptance'] is False and origin['full_port_complete'] is False, 'origin/provider overclaims proof scope')
    require(origin['requires_runtime_native_attestation'] is True, 'missing native actual-loader attestation requirement')
    contract_bytes = runtime_bundle['audit-contract.json']; contract = contract_from_bytes(contract_bytes)
    request = decode_json(runtime_bundle['runtime/request.json'])
    binding = _binding(request, origin, contract, runtime_bundle['root-activation.json'])
    request_file = runtime_bundle['protocol/request-digest.txt']
    require(origin['exact_request_sha256'] == origin['request_digest'] == sha(provider_bundle['exact-request.json']),
            'request digest does not bind the exact separately serialized full request')
    require(origin['request_digest_path'] == binding['run_directory'] + '/request-digest.txt' and
            origin['request_digest_file_sha256'] == sha(request_file) and
            binding['inputs'].get(origin['request_digest_path']) == sha(request_file),
            'immutable request-digest file is not an authenticated rechecked input')
    require(binding['inputs'][binding['audit_contract_path']] == sha(contract_bytes), 'audit contract is not an authenticated input')
    capture = decode_json(runtime_bundle['capture.json'])
    observations = _input_observations(capture['input_observations'], binding['inputs'])
    _generation_capture(capture, origin, observations)
    _provider_identity_boundary(origin, observations)
    engine, receipt = _replay_success(runtime_bundle, request, binding, capture, observations, contract_bytes, origin['runtime_native_files'])
    outer = _outer(runtime_bundle['outer-terminal.json'], capture, engine, runtime_anchors, binding)
    return {'schema': 'hol_stage2_linux_full_runtime_consistency_v1',
            'status': 'complete_pinned_runtime_replay_consistent_not_accepted',
            'runtime_member_hashes': dict(runtime_anchors['complete_member_hashes']),
            'origin_binding_sha256': origin['origin_binding_sha256'], 'provider_binding_sha256': origin['provider_binding_sha256'],
            'artifact_binding_sha256': origin['artifact_binding_sha256'],
            'samples_replayed': len(engine.samples), 'events_replayed': len(engine.events),
            'ordered35_registry_extension_verified': True, 'full_term_state_and_thirteen_labels_verified': True,
            'complete_protocol_membership_verified': True, 'direct_baseline_wait_and_outer_exit_zero_verified': True,
            'complete_actual_worker_native_mapping_selection_verified': True,
            'actual_whole_generation_elapsed_from_capture': outer['collected_monotonic'] - binding['generation_started_monotonic'],
            'v1_generation_setup_gap_accounted_by_additive_capture': True,
            'controls_v4_and_additive_adapter_capture_successor_required': True,
            'ready': False, 'activation_authorized': False, 'proof_acceptance': False, 'full_port_complete': False,
            'actual_acceptance_anchors': {'runtime': None, 'provider': None, 'outer': None, 'root': None},
            'independent_term_registration_and_root_acceptance_pending': True}
