"""Repository-only construction of an additive M2 consumer; no actual collection."""
from pathlib import Path
import ast
import difflib
import hashlib
import json

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
OLD = C / 'evidence/native-explicit-theorem-transport-source-v1'
OUT = C / 'evidence/native-explicit-theorem-transport-m2-source-v1'
OUT.mkdir(exist_ok=False)
raw = (OLD / 'transport_consumer.py').read_bytes()
assert hashlib.sha256(raw).hexdigest() == '55a2b1dd5d642b899970bcdf266242d8c38338fbe351cce6c76d0b7cb75e1afc'
old = raw.decode()
prefix, tail = old.split('def validate_stream(raw, ack, contract, m):', 1)
prefix = prefix.replace("SCHEMA = 'native_explicit_theorem_audit_raw_v1'", "SCHEMA = 'native_explicit_theorem_stderr_audit_raw_v1'")
prefix = prefix.replace('Pure closed-stream consistency checker; no IO, Lean execution or acceptance.',
                        'Pure M2 stderr consistency checker; no IO, Lean execution or acceptance.')
prefix = prefix.replace('run contract/collector ACK.', 'run contract, exact ACK bytes and exact collection bytes.')
prefix = prefix.replace('expectedStderrSha256 expectedStderrBytes',
                        'expectedStdoutSha256 expectedStdoutBytes auditChannel requiredStderrAsMessages')
prefix = prefix.replace("'native_explicit_theorem_run_contract_v1'", "'native_explicit_theorem_stderr_run_contract_v1'")
prefix = prefix.replace("'expectedStderrSha256'", "'expectedStdoutSha256'")
prefix = prefix.replace("nat(contract['expectedStderrBytes'])", """nat(contract['expectedStdoutBytes'])
    boolean(contract['requiredStderrAsMessages'])
    if (contract['auditChannel'] != 'stderr' or contract['requiredStderrAsMessages'] is not False
            or contract['expectedStdoutSha256'] != hashlib.sha256(b'').hexdigest()
            or contract['expectedStdoutBytes'] != '0'):
        fail('stderr route requires a false effective option and empty stdout')""")
transport = '''def parse_record(raw, label):
    if type(raw) is not bytes or not raw or not raw.endswith(b'\\n'):
        fail(label + ' must be complete canonical JSON plus LF')
    return parse_json(raw[:-1])


def collection_check(stdout, stderr, ack_raw, collection_raw, ack, contract):
    """Check reported collection consistency, never authenticate its supplier."""
    record = parse_record(collection_raw, 'collection')
    obj(record, 'schema nonce runContractSha256 ackSha256 ackBytes streams terminal complete errors')
    if record['schema'] != 'native_explicit_theorem_stderr_collection_v1':
        fail('collection schema')
    for key in ('nonce', 'runContractSha256', 'ackSha256'): sha(record[key])
    nat(record['ackBytes']); boolean(record['complete']); array(record['errors'])
    if (record['nonce'] != contract['nonce'] or record['runContractSha256'] != contract['runContractSha256']
            or record['ackSha256'] != hashlib.sha256(ack_raw).hexdigest()
            or record['ackBytes'] != str(len(ack_raw)) or record['complete'] is not True
            or record['errors'] != []):
        fail('exact collection/ACK identity or completeness differs')
    obj(record['streams'], 'stdout stderr')
    for name, raw in (('stdout', stdout), ('stderr', stderr)):
        observed = record['streams'][name]
        obj(observed, 'sha256 bytes eof complete truncated')
        sha(observed['sha256']); nat(observed['bytes'])
        for key in ('eof', 'complete', 'truncated'): boolean(observed[key])
        if (observed['sha256'] != hashlib.sha256(raw).hexdigest()
                or observed['bytes'] != str(len(raw)) or observed['eof'] is not True
                or observed['complete'] is not True or observed['truncated'] is not False):
            fail('complete actual ' + name + ' bytes and EOF required')
    terminal = record['terminal']
    obj(terminal, 'producerExit exited collected timedOut resourceStopped cancelled')
    nat(terminal['producerExit'])
    for key in ('exited', 'collected', 'timedOut', 'resourceStopped', 'cancelled'): boolean(terminal[key])
    if (terminal['producerExit'] != '0' or terminal['producerExit'] != ack['producerExit']
            or terminal['exited'] is not True or terminal['collected'] is not True
            or terminal['timedOut'] is not False or terminal['resourceStopped'] is not False
            or terminal['cancelled'] is not False):
        fail('collected successful terminal required; flush/footer is insufficient')


def validate_stream(stdout, stderr, ack_raw, collection_raw, contract, m):
    """Pure consistency of supplied bytes and reports; all actual gates stay open."""
    providers = contract_check(m, contract)
    if type(stdout) is not bytes or type(stderr) is not bytes:
        fail('actual complete stdout and stderr bytes required')
    if stdout != b'':
        fail('actual stdout must be empty, with no filtering or stream swapping')
    if not stderr or not stderr.endswith(b'\\n'):
        fail('complete LF-terminated stderr byte stream required')
    raw = stderr
    lines = raw[:-1].split(b'\\n')
    rows = [parse_json(line) for line in lines]
    ack = parse_record(ack_raw, 'ACK')
    obj(ack, 'schema nonce runContractSha256 auditChannel stdoutSha256 stdoutBytes records '
             'stderrSha256 stderrBytes producerExit collected complete')
    if ack['schema'] != 'native_explicit_theorem_stderr_collector_ack_v1': fail('ACK schema')
    for field in ('nonce', 'runContractSha256', 'stdoutSha256', 'stderrSha256'): sha(ack[field])
    for field in ('stdoutBytes', 'records', 'stderrBytes', 'producerExit'): nat(ack[field])
    for field in ('collected', 'complete'): boolean(ack[field])
    if (ack['nonce'] != contract['nonce'] or ack['runContractSha256'] != contract['runContractSha256']
            or ack['auditChannel'] != 'stderr'
            or ack['stdoutSha256'] != hashlib.sha256(stdout).hexdigest()
            or ack['stdoutBytes'] != str(len(stdout)) or ack['records'] != str(len(rows))
            or ack['stdoutSha256'] != contract['expectedStdoutSha256']
            or ack['stdoutBytes'] != contract['expectedStdoutBytes']
            or ack['stderrSha256'] != hashlib.sha256(stderr).hexdigest()
            or ack['stderrBytes'] != str(len(stderr))
            or ack['producerExit'] != '0' or ack['collected'] is not True or ack['complete'] is not True):
        fail('independently bound stderr ACK mismatch or unsuccessful process')
    collection_check(stdout, stderr, ack_raw, collection_raw, ack, contract)
'''
tail = '    count = len(contract[\'expectedConstantNames\'])' + tail.split('    count = len(contract[\'expectedConstantNames\'])', 1)[1]
tail = tail.replace("'authorities mainModule universePolicy checkedConstantCount checkedCSimpCount')",
                    "'authorities mainModule universePolicy checkedConstantCount checkedCSimpCount auditChannel stderrAsMessages')")
tail = tail.replace("    for field in ('candidateSha256', 'emitterSha256'", """    boolean(header['stderrAsMessages'])
    if header['auditChannel'] != 'stderr' or header['stderrAsMessages'] is not False:
        fail('stderr header channel and false effective-option observation required')
    for field in ('candidateSha256', 'emitterSha256'""", 1)
tail = tail.replace("'native_explicit_theorem_stream_consistency_v1'", "'native_explicit_theorem_stderr_stream_consistency_v1'")
tail = tail.replace("'stdout_sha256': hashlib.sha256(raw).hexdigest(),", """'audit_payload_channel': 'stderr',
            'stdout_sha256': hashlib.sha256(stdout).hexdigest(),
            'stderr_sha256': hashlib.sha256(stderr).hexdigest(),
            'ack_sha256': hashlib.sha256(ack_raw).hexdigest(),
            'collection_sha256': hashlib.sha256(collection_raw).hexdigest(),
            'actual_collection_authenticated': False,
            'effective_outer_wrapper_condition_authenticated': False,""")
tail = tail.replace('Contract, ACK, environment/provider enumeration and kernel calls require independent runtime authentication;',
                    'Contract, original process streams, ACK, collection/EOF/terminal observations, both isolation conditions, environment/provider enumeration and kernel calls require independent runtime authentication;')
new = prefix + transport + tail
ast.parse(new)
(OUT / 'stderr_consumer.py').open('x').write(new)
(OUT / 'm1-m2-source.diff').open('x').write(''.join(difflib.unified_diff(old.splitlines(True), new.splitlines(True), fromfile='frozen_M1', tofile='additive_M2')))
old_ast, new_ast = ast.parse(old), ast.parse(new)
old_defs = {n.name: n for n in old_ast.body if isinstance(n, ast.FunctionDef)}
new_defs = {n.name: n for n in new_ast.body if isinstance(n, ast.FunctionDef)}
unchanged = sorted(set(old_defs) - {'contract_check', 'validate_stream'})
assert all(ast.dump(old_defs[n], include_attributes=False) == ast.dump(new_defs[n], include_attributes=False) for n in unchanged)
old_semantic = old.split('    constants, by_name, const_rows =', 1)[1].split("    return {'schema':", 1)[0]
new_semantic = new.split('    constants, by_name, const_rows =', 1)[1].split("    return {'schema':", 1)[0]
assert old_semantic == new_semantic
old_contract_semantic = old.split("    if contract['roots'] !=", 1)[1].split('\n\ndef safety', 1)[0]
new_contract_semantic = new.split("    if contract['roots'] !=", 1)[1].split('\n\ndef safety', 1)[0]
assert old_contract_semantic == new_contract_semantic
audit = {'schema': 'native_stderr_M2_source_conservation_v1',
    'old_consumer_sha256': hashlib.sha256(raw).hexdigest(),
    'new_consumer_sha256': hashlib.sha256(new.encode()).hexdigest(),
    'unchanged_AST_functions': unchanged,
    'full_constant_root_graph_compiled_view_obligations_footer_block_byte_identical': True,
    'semantic_block_sha256': hashlib.sha256(old_semantic.encode()).hexdigest(),
    'provider_environment_authority_contract_tail_byte_identical': True,
    'contract_tail_sha256': hashlib.sha256(old_contract_semantic.encode()).hexdigest(),
    'no_M1_consumer_call_or_dynamic_import': True, 'source_only': True,
    'actual_Lean_execution': False, 'proof_acceptance': False, 'full_port_complete': False}
with (OUT / 'source-conservation.json').open('x') as f:
    json.dump(audit, f, indent=2, sort_keys=True); f.write('\n')
print(json.dumps({'consumer_sha256': audit['new_consumer_sha256'], 'unchanged_functions': len(unchanged),
                  'semantic_block_byte_identical': True, 'full_port_complete': False}))
