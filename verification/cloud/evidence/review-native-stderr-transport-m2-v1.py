"""Independent M2 pure-source review. No actual native or collector operations."""
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch
import ast
import builtins
import contextlib
import copy
import difflib
import hashlib
import io
import json
import os
import re
import socket
import stat
import subprocess
import sys

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
AUTHOR = C / 'evidence/native-explicit-theorem-transport-m2-source-v1'
OUT = C / 'evidence/native-explicit-theorem-transport-m2-independent-v1'
OUT.mkdir(exist_ok=False)
ORIGINAL_OPEN = builtins.open
pins = {}
blocked = []
fixture_phase = False
allowed = {str(p) for p in AUTHOR.iterdir() if p.is_file()}
allowed.update(str(C / name) for name in (
    'native-explicit-theorem-transport-m2-source-v1.json',
    'NATIVE_EXPLICIT_THEOREM_TRANSPORT_M2_SOURCE_V1.md',
    'evidence/native-explicit-theorem-transport-m2-freeze-terminal-v1.json'))


def guard(event, args):
    if event == 'open':
        path = Path(os.fsdecode(args[0])).absolute() if isinstance(args[0], (str, bytes, os.PathLike)) else None
        if fixture_phase or builtins.open is not ORIGINAL_OPEN:
            blocked.append({'event': event, 'path': str(path), 'phase': 'pure fixture'})
            raise RuntimeError('file access inside pure fixture')
        mode, flags = args[1] or '', args[2] if len(args) > 2 else 0
        write = any(x in mode for x in 'wax+') or flags & (os.O_WRONLY | os.O_RDWR | os.O_CREAT)
        if path is None or not (path.is_relative_to(OUT) if write else str(path) in allowed or path.is_relative_to(OUT)):
            blocked.append({'event': event, 'path': str(path)})
            raise RuntimeError('outside exact retained-source input set')
    if event.startswith(('subprocess.', 'socket.')) or event in ('os.system', 'os.fork', 'os.posix_spawn'):
        blocked.append({'event': event})
        raise RuntimeError('process/network forbidden')


sys.addaudithook(guard)


def read(path, sha=None, size=None):
    path = Path(path)
    if not path.is_absolute():
        path = ROOT / path
    assert path.is_relative_to(ROOT) and path.resolve() == path
    assert str(path) in allowed or path.is_relative_to(OUT)
    assert not str(path).endswith(('.tar', '.tgz', '.tar.gz', '.tar.xz', '.tar.zst', '.zip', '.7z', '.olean', '.so'))
    before = path.lstat()
    assert stat.S_ISREG(before.st_mode)
    raw = path.read_bytes()
    signature = lambda s: (s.st_dev, s.st_ino, s.st_mode, s.st_nlink, s.st_size, s.st_mtime_ns, s.st_ctime_ns)
    assert signature(before) == signature(path.lstat())
    digest = hashlib.sha256(raw).hexdigest()
    assert sha is None or digest == sha, str(path)
    assert size is None or len(raw) == size, str(path)
    pins[str(path)] = {'bytes': len(raw), 'sha256': digest}
    return raw


def doc(path, sha=None):
    return json.loads(read(path, sha))


def save(name, value):
    with (OUT / name).open('x') as file:
        json.dump(value, file, sort_keys=True, indent=2, allow_nan=False)
        file.write('\n')


candidate = doc(C / 'native-explicit-theorem-transport-m2-source-v1.json',
    'e0a928076359efc3d34b896301bd3467e99f6042d0790c69a8460859f5facd1e')
manifest = doc(AUTHOR / 'manifest.json', 'eaed55887bcd3954e3241e3f5687eea44a972f1f3f8d3ee463dddce38bd75c8b')
doc(AUTHOR / 'source-freeze.json', '0d6a9ebb4c713f3dcadfac9da2193781ebba012ee282760aa181b03729aeec11')
doc(C / 'evidence/native-explicit-theorem-transport-m2-freeze-terminal-v1.json',
    'd7bb4a79789b9cc0487f76382abc4f9d1d1eb1a94cc4ebb16183bfab17807641')
input_records = doc(AUTHOR / 'input-pins.json')['files']
assert len(input_records) == 3467
for path in input_records:
    p = Path(path)
    assert p.is_relative_to(ROOT) and p.resolve() == p
    allowed.add(str(p))
for path, row in manifest['files'].items():
    allowed.add(str(ROOT / path))
    read(path, row['sha256'], row['bytes'])
for path, row in input_records.items():
    read(path, row['sha256'], row['bytes'])
# The sole compressed member is retained inventory metadata. It is hashed as
# opaque frozen bytes, never decompressed or followed to original runtime paths.
compressed = [path for path in input_records if path.endswith('.gz')]
assert len(compressed) == 1 and compressed[0].endswith('/conagua-inventory.json.gz')

old_path = C / 'evidence/native-explicit-theorem-transport-source-v1/transport_consumer.py'
model_path = C / 'evidence/native-explicit-theorem-audit-source-v1/source_spec_model.py'
old = read(old_path, '55a2b1dd5d642b899970bcdf266242d8c38338fbe351cce6c76d0b7cb75e1afc').decode()
new = read(AUTHOR / 'stderr_consumer.py', '3095719740803d1fe6353bdeab32d80fea343301d7dccffad92c54c9d76846e4').decode()
old_tree, new_tree = ast.parse(old), ast.parse(new)
old_defs = {n.name: n for n in old_tree.body if isinstance(n, ast.FunctionDef)}
new_defs = {n.name: n for n in new_tree.body if isinstance(n, ast.FunctionDef)}
stable = sorted(set(old_defs) - {'contract_check', 'validate_stream'})
assert len(stable) == 20
assert set(new_defs) - set(old_defs) == {'parse_record', 'collection_check'}
assert set(old_defs) <= set(new_defs)
helper_hashes = {}
for name in stable:
    before = ast.dump(old_defs[name], include_attributes=False)
    after = ast.dump(new_defs[name], include_attributes=False)
    assert before == after
    helper_hashes[name] = hashlib.sha256(before.encode()).hexdigest()
semantic_start, semantic_end = '    constants, by_name, const_rows =', "    return {'schema':"
semantic0 = old.split(semantic_start, 1)[1].split(semantic_end, 1)[0]
semantic1 = new.split(semantic_start, 1)[1].split(semantic_end, 1)[0]
tail0 = old.split("    if contract['roots'] !=", 1)[1].split('\n\ndef safety', 1)[0]
tail1 = new.split("    if contract['roots'] !=", 1)[1].split('\n\ndef safety', 1)[0]
assert semantic0 == semantic1 and tail0 == tail1
conservation = doc(AUTHOR / 'source-conservation.json')
assert conservation['unchanged_AST_functions'] == stable
assert hashlib.sha256(semantic1.encode()).hexdigest() == conservation['semantic_block_sha256']
assert hashlib.sha256(tail1.encode()).hexdigest() == conservation['contract_tail_sha256']
diff = ''.join(difflib.unified_diff(old.splitlines(keepends=True), new.splitlines(keepends=True), fromfile='frozen_M1', tofile='additive_M2'))
assert diff.encode() == read(AUTHOR / 'm1-m2-source.diff')
imports = [n for n in new_tree.body if isinstance(n, (ast.Import, ast.ImportFrom))]
assert [ast.dump(n, include_attributes=False) for n in imports] == [ast.dump(n, include_attributes=False) for n in old_tree.body if isinstance(n, (ast.Import, ast.ImportFrom))]
assert [a.name for n in imports for a in n.names] == ['hashlib', 'json', 're']
for node in ast.walk(new_tree):
    if isinstance(node, ast.Call):
        name = node.func.id if isinstance(node.func, ast.Name) else node.func.attr if isinstance(node.func, ast.Attribute) else None
        assert name not in {'open', 'exec', 'eval', '__import__', 'Popen', 'socket', 'read_bytes', 'write_bytes', 'read_text', 'write_text'}
old_globals = {n.targets[0].id: n.value for n in old_tree.body if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name)}
new_globals = {n.targets[0].id: n.value for n in new_tree.body if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name)}
for name in ('GATES', 'HEX', 'NAT'):
    assert ast.dump(old_globals[name], include_attributes=False) == ast.dump(new_globals[name], include_attributes=False)
collector = doc(AUTHOR / 'collector-source-contract.json')
assert len(collector['actual']) == 12 and all(v is None for v in collector['actual'].values())
assert collector['process_collector_implemented'] is False and collector['outer_runtime_authenticator_implemented'] is False
save('source-conservation-independent.json', {
    'schema': 'native_stderr_M2_independent_conservation_v1', 'helper_AST_sha256': helper_hashes,
    'semantic_block_sha256': hashlib.sha256(semantic1.encode()).hexdigest(),
    'contract_tail_sha256': hashlib.sha256(tail1.encode()).hexdigest(),
    'exact_diff_reproduced': True, 'new_functions': ['parse_record', 'collection_check'],
    'imports_and_other_globals_unchanged': True, 'no_dynamic_IO_or_M1_consumer_call': True,
    'all12_actual_collector_anchors_null': True, 'all10_compiled_gates_open': True,
    'proof_acceptance': False, 'full_port_complete': False})

# Exact byte copies move only __file__/HERE and the output location into a fresh
# sibling packet. The test and consumer source bytes are not transformed.
test_bytes = read(AUTHOR / 'test_stderr_transport.py', '7a34f3a27c9146ac3b736ff6e34451aa7b9b0f219b2b244235d70e30411ffd54')
for name, raw in (('test_stderr_transport.py', test_bytes), ('stderr_consumer.py', new.encode())):
    with (OUT / name).open('xb') as file:
        file.write(raw)
    assert read(OUT / name) == raw
namespace = {'__name__': 'independent_M2_fixture_replay', '__file__': str(OUT / 'test_stderr_transport.py')}
saved_argv = sys.argv
sys.argv = [str(OUT / 'test_stderr_transport.py'), 'author-pure-replay.json']
captured = io.StringIO()
try:
    with contextlib.redirect_stdout(captured):
        exec(compile(test_bytes, str(OUT / 'test_stderr_transport.py'), 'exec'), namespace)
finally:
    sys.argv = saved_argv
replay = doc(OUT / 'author-pure-replay.json')
assert replay == doc(AUTHOR / 'test-results-v1.json')
assert replay['total'] == replay['passed'] == 541 and replay['failed'] == []
assert sum(row['detail'] == 'accepted synthetic consistency' for row in replay['cases']) == 13

c, m = namespace['c'], namespace['m']
fixture, encode, ack, collection = [namespace[name] for name in ('fixture', 'encode', 'ack', 'collection')]
def raw_wire(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(',', ':'), allow_nan=False).encode() + b'\n'
def packet(rows=None, contract=None, stdout=b'', stderr=None, ack_change=None, collection_change=None):
    default_rows, default_contract = fixture()
    rows = default_rows if rows is None else rows
    contract = default_contract if contract is None else contract
    stderr = b''.join(raw_wire(row) for row in rows) if stderr is None else stderr
    acknowledgment = ack(stderr, contract, stdout)
    if ack_change:
        ack_change(acknowledgment)
    acknowledgment_raw = raw_wire(acknowledgment)
    observed = collection(stdout, stderr, acknowledgment, acknowledgment_raw)
    if collection_change:
        collection_change(observed)
    return [stdout, stderr, acknowledgment_raw, raw_wire(observed), contract, m]
def change(value, path, replacement):
    for key in path[:-1]:
        value = value[key]
    value[path[-1]] = replacement
def case(label, inputs, expected=False, limitation=False):
    try:
        result = c.validate_stream(*inputs)
    except (ValueError, UnicodeError) as error:
        assert not expected, (label, str(error))
        checks.append({'case': label, 'expected': 'refused', 'passed': True, 'refusal': type(error).__name__})
        return
    assert expected, 'unexpected acceptance: ' + label
    for key in ('actual_audit_accepted', 'proof_acceptance', 'compiled_trust_accepted', 'full_port_complete',
                'actual_collection_authenticated', 'effective_outer_wrapper_condition_authenticated'):
        assert result[key] is False
    assert result['open_gates'] == c.GATES and len(c.GATES) == 10
    assert result['audit_payload_channel'] == 'stderr'
    for index, field in ((0, 'stdout_sha256'), (1, 'stderr_sha256'), (2, 'ack_sha256'), (3, 'collection_sha256')):
        assert result[field] == hashlib.sha256(inputs[index]).hexdigest()
    checks.append({'case': label, 'expected': 'authentication_limit_witness' if limitation else 'consistency_only', 'passed': True})
def forbidden(*args, **kwargs):
    raise RuntimeError('side effect inside independent fixture')

checks = []
with patch.object(builtins, 'open', forbidden), patch.object(Path, 'open', forbidden), \
        patch.object(subprocess, 'Popen', forbidden), patch.object(socket, 'socket', forbidden):
    fixture_phase = True
    baseline = packet()
    case('exact hashes returned for four independently supplied byte arguments', baseline, True)
    # Non-byte inputs cannot be accepted through Python coercions/subclasses.
    class ByteSubclass(bytes):
        pass
    for index, label in enumerate(('stdout', 'stderr', 'ACK', 'collection')):
        for conversion in (bytearray, memoryview, ByteSubclass):
            data = packet(); data[index] = conversion(data[index])
            case(label + ' rejects ' + conversion.__name__, data)
    # Rebind collection identity to each malformed ACK, so rejection cannot be
    # credited merely to a stale collection hash.
    for index, label in ((2, 'ACK'), (3, 'collection')):
        original = baseline[index]
        value = json.loads(original)
        variants = [
            ('reverse key order', json.dumps(dict(reversed(list(value.items()))), ensure_ascii=False, separators=(',', ':')).encode() + b'\n'),
            ('escaped ASCII key', original.replace(b'"schema"', b'"\\u0073chema"', 1)),
            ('escaped equivalent stderr string', original.replace(b'stderr', b'\\u0073tderr', 1)),
            ('CRLF ending', original[:-1] + b'\r\n'),
            ('trailing tab', original[:-1] + b'\t\n'),
            ('duplicate equal complete', original[:-2] + b',"complete":true}\n'),
            ('second JSON object', original + b'{}\n'),
            ('NUL after object', original[:-1] + b'\0\n'),
            ('UTF16 encoding', original.decode().encode('utf-16')),
        ]
        for description, raw in variants:
            data = packet(); data[index] = raw
            if index == 2:
                co = collection(data[0], data[1], json.loads(baseline[2]), raw)
                data[3] = raw_wire(co)
            case(label + ' canonical-byte boundary: ' + description, data)
    # JSON number, Boolean and noncanonical decimal-string aliases reach the
    # consumer as raw bytes; the fixture encoder does not pre-reject them.
    invalid_nats = ['00', '+0', '-0', ' 0', '0 ', '٠', '0\n', '0e0', 0, True]
    for field in ('stdoutBytes', 'stderrBytes', 'records', 'producerExit'):
        for value in invalid_nats:
            case('ACK Nat ' + field + ' ' + repr(value),
                 packet(ack_change=lambda obj, field=field, value=value: obj.update({field: value})))
    for path in (('ackBytes',), ('streams', 'stdout', 'bytes'), ('streams', 'stderr', 'bytes'), ('terminal', 'producerExit')):
        for value in invalid_nats:
            case('collection Nat ' + '.'.join(path) + ' ' + repr(value),
                 packet(collection_change=lambda obj, path=path, value=value: change(obj, path, value)))
    for value in invalid_nats:
        rows, contract = fixture(); contract['expectedStdoutBytes'] = value
        case('contract empty-byte count ' + repr(value), packet(rows, contract))
    for path in (('complete',), ('streams', 'stdout', 'eof'), ('streams', 'stderr', 'eof'),
                 ('streams', 'stdout', 'complete'), ('streams', 'stderr', 'complete'),
                 ('streams', 'stdout', 'truncated'), ('streams', 'stderr', 'truncated'),
                 ('terminal', 'exited'), ('terminal', 'collected'), ('terminal', 'timedOut'),
                 ('terminal', 'resourceStopped'), ('terminal', 'cancelled')):
        for value in (None, 'false', []):
            case('collection exact Boolean ' + '.'.join(path) + ' ' + repr(value),
                 packet(collection_change=lambda obj, path=path, value=value: change(obj, path, value)))
    # Named-channel roles survive attacks that coherently rebind every declared hash.
    rows, contract = fixture(); raw = encode(rows)
    changed_contract = copy.deepcopy(contract)
    changed_contract['expectedStdoutBytes'] = '1'
    changed_contract['expectedStdoutSha256'] = hashlib.sha256(b'x').hexdigest()
    case('nonempty stdout with fully rebound ACK collection and contract', packet(rows, changed_contract, stdout=b'x'))
    case('coherently swapped actual channels', packet(rows, contract, stdout=raw, stderr=b''))
    case('canonical extra diagnostic record with fresh all-channel identities', packet(rows, contract, stderr=raw + raw_wire({'diagnostic': 'extra'})))
    case('stderr whole transcript nested into one JSON record', packet(rows, contract, stderr=raw_wire({'payload': raw.decode()})))
    case('canonical duplicate footer with fresh ACK and collection', packet(rows, contract, stderr=raw + raw_wire(rows[-1])))
    case('footer alone with fresh ACK and collection', packet(rows, contract, stderr=raw_wire(rows[-1])))
    case('canonical payload cannot override incomplete EOF', packet(collection_change=lambda obj: obj['streams']['stderr'].update(eof=False)))
    case('extra claimed flush does not replace terminal evidence', packet(collection_change=lambda obj: obj['terminal'].update(flushed=True)))
    case('original-tool claim cannot be smuggled into collection schema', packet(collection_change=lambda obj: obj.update(originalToolTerminalAuthenticated=True)))
    for index in range(10):
        changed = copy.deepcopy(rows); changed[-2]['gates'][index]['status'] = 'closed'
        case('coherently rehashed compiled gate cannot close: ' + str(index), packet(changed, contract))
    for field in ('schema', 'auditChannel', 'stderrAsMessages'):
        changed = copy.deepcopy(rows)
        changed[0][field] = {'schema': 'native_explicit_theorem_audit_raw_v1', 'auditChannel': 'stdout', 'stderrAsMessages': True}[field]
        case('rehashed header cannot switch route: ' + field, packet(changed, contract))
    # Show the two distinct byte-binding failure points before complete rebinding.
    changed_rows = copy.deepcopy(rows)
    changed_rows[-2]['gates'][0]['detail'] = 'Independent Unicode λ 🐈 detail with escaped\nnewline'
    changed_packet = packet(changed_rows, contract)
    stale_ack = list(changed_packet); stale_ack[2] = baseline[2]
    stale_ack[3] = raw_wire(collection(stale_ack[0], stale_ack[1], json.loads(baseline[2]), baseline[2]))
    case('changed complete payload cannot retain prior ACK', stale_ack)
    stale_collection = list(changed_packet); stale_collection[3] = baseline[3]
    case('changed ACK cannot retain prior collection identity', stale_collection)
    case('freshly rebound canonical Unicode payload returns exact new identities', changed_packet, True)
    nonce_rows, nonce_contract = fixture()
    nonce_contract['nonce'] = 'a' * 64; nonce_rows[0]['nonce'] = 'a' * 64
    case('coherent fresh nonce is only supplier-assumed consistency', packet(nonce_rows, nonce_contract), True, True)
    case('fully fabricated EOF and terminal claims never authenticate original terminal', packet(), True, True)
    fixture_phase = False

assert not blocked and all(row['passed'] for row in checks)
save('independent-test-results.json', {
    'schema': 'native_stderr_M2_independent_pure_cases_v1', 'cases': checks,
    'total': len(checks), 'passed': len(checks),
    'refusals': sum(row['expected'] == 'refused' for row in checks),
    'positive_consistency_cases': sum(row['expected'] == 'consistency_only' for row in checks),
    'authentication_limit_witnesses': sum(row['expected'] == 'authentication_limit_witness' for row in checks),
    'actual_Lean_or_collector_execution': False, 'original_terminal_authenticated': False,
    'proof_acceptance': False, 'original_D_satisfied': False, 'full_port_complete': False})
save('replay-method.json', {
    'schema': 'native_stderr_M2_independent_replay_method_v1',
    'test_source_bytes_unchanged': True, 'consumer_source_bytes_unchanged': True,
    'only_runtime_file_location_and_output_basename_changed': True,
    'author_fixture_count': 541, 'exact_author_results_reproduced': True,
    'source_or_fixture_side_effects_blocked': True, 'prohibited_access_attempts': blocked,
    'compressed_inventory_metadata_only_hashed_not_decoded': compressed,
    'external_runtime_paths_never_dereferenced': True,
    'actual_Lean_or_collector_execution': False, 'full_port_complete': False})
for path, row in list(pins.items()):
    read(path, row['sha256'], row['bytes'])
save('checked-inputs.json', {'schema': 'native_stderr_M2_independent_checked_inputs_v1',
    'files': pins, 'count': len(pins), 'all3467_author_input_pins_rehashed': True,
    'prohibited_access_attempts': blocked, 'actual_runtime_or_archive_payload_access': False,
    'proof_acceptance': False, 'full_port_complete': False})
print(json.dumps({'author_cases': 541, 'independent_cases': len(checks), 'checked_repository_files': len(pins),
                  'unchanged_M1_helper_ASTs': len(stable), 'prohibited_accesses': len(blocked),
                  'actual_Lean_or_collector_execution': False, 'full_port_complete': False}), flush=True)
