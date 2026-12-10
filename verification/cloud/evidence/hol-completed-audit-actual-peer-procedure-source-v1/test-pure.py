"""Fictional pure fixtures only; never call the complete post validator."""
from pathlib import Path
import ast
import copy
import datetime
import hashlib
import json
import shlex

C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
D = C / 'evidence/hol-completed-audit-actual-peer-procedure-source-v1'
V = C / 'evidence/hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py'
P = C / 'evidence/hol-remaining100-completed-audit-post-capture-source-v2/actual-peer-contract.py'
F = V.parent / 'test-pure.py'
def load(path, digest):
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == digest
    scope = {'__name__': '_fictional_source_only', '__file__': str(path)}
    exec(compile(raw, str(path), 'exec'), scope)
    return scope
v = load(V, '35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3')
p = load(P, 'cecc6f5d7411360bbdab66878b6b3ecdc483088f4e403e5a49352f283bcea6d3')
s = {'__name__': '_fictional_supplement', '__file__': str(D / 'supplement.py')}
exec(compile((D / 'supplement.py').read_bytes(), str(D / 'supplement.py'), 'exec'), s)
# Reuse only the author's explicitly fictional report data assignments, not
# its test driver, guard extraction or any actual validate() invocation.
raw = F.read_bytes(); assert hashlib.sha256(raw).hexdigest() == 'eca0da02412724181d4cacec7ccef86d03e484e48661051783847fc5fcd556fc'
chosen = {'h', 'frame', 'ledger', 'refs', 'receipts', 'report'}
nodes = [n for n in ast.parse(raw).body if isinstance(n, ast.Assign) and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name) and n.targets[0].id in chosen]
assert len(nodes) == len(chosen)
fixture = {'ns': v, 'hashlib': hashlib}
exec(compile(ast.Module(body=nodes, type_ignores=[]), '<six-fictional-report-assignments>', 'exec'), fixture)
checks = []
def accept(name, call):
    call(); checks.append({'name': name, 'passed': True, 'expected': 'accept'})
def refuse(name, call):
    try:
        call()
    except (ValueError, KeyError, TypeError, AssertionError):
        checks.append({'name': name, 'passed': True, 'expected': 'refuse'})
    else:
        raise AssertionError('accepted negative fixture: ' + name)
def changed(value, edit):
    result = copy.deepcopy(value); edit(result); return result

report = fixture['report']; ledger = fixture['ledger']
ledger['exports'] = ['fictional_export_' + str(i) for i in range(516)]
constants = {'scope': v['SCOPE'], 'producer_sha256': v['PRODUCER_SHA'], 'auditor_sha256': v['AUDITOR_SHA'],
             'plan_sha256': v['PLAN_SHA'], 'runtime_scope': report['runtime_scope'],
             'source_scope': report['source_scope'], 'snapshot_scope': v['SNAPSHOT_SCOPE']}
metrics = {k: report[k] for k in ('new_resource_samples', 'maximum_sampled_group_rss_bytes', 'minimum_effective_headroom_bytes', 'runtime_seconds')}
def vr(value):
    return s['complete_report'](value, ledger, {'exports': list(ledger['exports'])}, {'toolchain_frame': fixture['frame']},
                                fixture['refs'], fixture['receipts'], metrics, constants)
accept('independent-all30-report-fields', lambda: vr(report))
for key in sorted(s['REPORT_KEYS']):
    refuse('missing-report-field:' + key, lambda key=key: vr(changed(report, lambda x: x.pop(key))))
for key in sorted(s['REPORT_KEYS'] - {'prior_chain', 'terminal_observations'}):
    refuse('altered-report-field:' + key, lambda key=key: vr(changed(report, lambda x: x.update({key: None}))))
for name, edit in {
    'extra-report-field': lambda x: x.update(extra=True),
    'receipt-order': lambda x: x['all_new_receipt_hashes'].reverse(),
    'false-prior-count': lambda x: x['prior_chain'].update(accepted_command_count=True),
    'zero-prior-samples': lambda x: x['prior_chain'].update(resource_samples=0),
    'wrong-prior-frame': lambda x: x['prior_chain'].update(selected_toolchain_frame_sha256='f' * 64),
    'atomic-snapshot-claim': lambda x: x['terminal_observations'].update(scope='atomic'),
    'guard-zero-tree-substituted-for-report': lambda x: x['terminal_observations'].update(tree_count=0),
    'invalid-snapshot-hash': lambda x: x['terminal_observations'].update(paths_sha256='not a digest'),
}.items():
    refuse(name, lambda edit=edit: vr(changed(report, edit)))

argv = ['/fictional/python', '-I', '-B', '-c', 'fictional exact loader']
envelope = {'fictional_envelope': True, 'exit_code': 0}
stdout = s['canon'](envelope) + '\n'
start = {'tool': 'exec_command', 'arguments': {'cmd': shlex.join(argv), 'workdir': s['ROOT'], 'yield_time_ms': 1000, 'max_output_tokens': 4000},
         'tool_result': {'chunk_id': 'fixture-start', 'wall_time_seconds': 0.1, 'original_token_count': 3, 'output': stdout[:7], 'session_id': 999}}
poll = {'tool': 'write_stdin', 'arguments': {'session_id': 999, 'chars': '', 'yield_time_ms': 1000, 'max_output_tokens': 4000},
        'tool_result': {'chunk_id': 'fixture-terminal', 'wall_time_seconds': 0.1, 'original_token_count': 6, 'output': stdout[7:], 'exit_code': 0}, 'recorded_utc': '2030-01-01T00:00:01Z'}
collection = {'schema': s['POST_SCHEMA'], 'recorded_utc': '2030-01-01T00:00:02Z', 'session_id': 999,
              **{k: poll[k] for k in ('tool', 'arguments', 'tool_result')}, 'start': start, 'collections': [poll],
              'direct_tool_terminal_collected': True, 'proof_acceptance': False, 'full_port_complete': False}
def vh(value, schema=s['POST_SCHEMA']):
    return s['complete_tool_history'](value, argv, envelope, schema)
accept('complete-audit-start-and-terminal', lambda: vh(collection))
capture = changed(collection, lambda x: x.update(schema=s['CAPTURE_SCHEMA']))
accept('complete-capture-start-and-terminal', lambda: vh(capture, s['CAPTURE_SCHEMA']))
direct = copy.deepcopy(collection); direct['start']['tool_result'] = {**poll['tool_result'], 'output': stdout}
direct.update(session_id=None, collections=[], **{k: direct['start'][k] for k in ('tool', 'arguments', 'tool_result')})
accept('direct-exec-terminal', lambda: vh(direct))
for name, edit in {
    'missing-poll': lambda x: x.update(collections=[]),
    'duplicate-poll': lambda x: x['collections'].append(copy.deepcopy(x['collections'][0])),
    'extra-terminal-field': lambda x: x['tool_result'].update(inferred=True),
    'wrong-session': lambda x: x.update(session_id=42729),
    'boolean-session': lambda x: x.update(session_id=True),
    'wrong-poll-session': lambda x: x['arguments'].update(session_id=998),
    'poll-input': lambda x: x['arguments'].update(chars='exit'),
    'nonzero-terminal': lambda x: x['tool_result'].update(exit_code=1),
    'boolean-zero-terminal': lambda x: x['tool_result'].update(exit_code=False),
    'invented-direct-terminal': lambda x: x.update(direct_tool_terminal_collected=False),
    'missing-start-output': lambda x: x['start']['tool_result'].update(output=''),
    'extra-output': lambda x: x['tool_result'].update(output=x['tool_result']['output'] + 'extra'),
    'truncated-output': lambda x: x['tool_result'].update(output='[truncated]'),
    'terminal-retains-session': lambda x: x['tool_result'].update(session_id=999),
    'preterminal-exit': lambda x: x['start']['tool_result'].update(exit_code=0),
    'shell-wrapper': lambda x: x['start']['arguments'].update(cmd='bash -c ' + x['start']['arguments']['cmd']),
    'wrong-cwd': lambda x: x['start']['arguments'].update(workdir='/fictional'),
    'tty': lambda x: x['start']['arguments'].update(tty=True),
    'collection-predates-poll': lambda x: x.update(recorded_utc='2029-01-01T00:00:00Z'),
    'bad-source-schema': lambda x: x.update(schema='invented'),
}.items():
    refuse('tool:' + name, lambda edit=edit: vh(changed(collection, edit)))

rows, recipes, refs, receipts, requests = [], [], [], [], []
for i in range(106):
    attempt = '/fictional/attempt-' + str(i)
    began = (datetime.datetime(2030, 1, 1, tzinfo=datetime.timezone.utc) + datetime.timedelta(seconds=2*i)).isoformat()
    ended = (datetime.datetime(2030, 1, 1, tzinfo=datetime.timezone.utc) + datetime.timedelta(seconds=2*i+1)).isoformat()
    common = {'command': ['fictional-command', str(i)], 'cwd': '/fictional', 'inputs': {'/fictional/input': 'a' * 64},
              'executable': {'path': '/fictional/executable', 'sha256': 'b' * 64}, 'expected_outputs': ['/fictional/output'],
              'runner_sha256': 'c' * 64, 'policy': {'fictional': True}, 'started_utc': began,
              'proof_acceptance': False, 'full_port_complete': False}
    receipt = {**common, 'outputs': {'/fictional/output': 'd' * 64}, 'finished_utc': ended, 'status': 'command_passed_not_proof_accepted', 'exit_code': 0, 'failure': None}
    request = {**common, 'status': 'not_started', 'exit_code': None, 'failure': None}
    ref = {'path': attempt + '/receipt.json', 'sha256': hashlib.sha256(str(i).encode()).hexdigest()}
    row = {k: receipt[k] for k in ('command', 'cwd', 'executable', 'outputs', 'runner_sha256', 'status')}
    row.update(label='label-' + str(i), attempt=attempt, receipt_sha256=ref['sha256'], inputs_sha256=hashlib.sha256(s['canon'](receipt['inputs']).encode()).hexdigest())
    rows.append(row); recipes.append({'label': row['label'], 'command': row['command']}); refs.append(ref); receipts.append(receipt); requests.append(request)
def vv(a=rows, b=recipes, c=refs, d=receipts, e=requests):
    return s['original_receipt_vector'](a, b, c, d, e)
accept('complete106-independent-metadata', lambda: vv())
refuse('105-receipts', lambda: vv(d=receipts[:-1]))
refuse('duplicate-receipt', lambda: vv(c=[refs[0], *refs[:-1]]))
refuse('receipt-order', lambda: vv(c=list(reversed(refs))))
refuse('recipe-order', lambda: vv(b=list(reversed(recipes))))
for field in ('command', 'cwd', 'executable', 'outputs', 'runner_sha256', 'status', 'inputs_sha256', 'receipt_sha256'):
    refuse('row-field:' + field, lambda field=field: vv(a=changed(rows, lambda x: x[55].update({field: None}))))
for field in ('inputs', 'expected_outputs', 'policy', 'started_utc'):
    refuse('request-field:' + field, lambda field=field: vv(e=changed(requests, lambda x: x[105].update({field: None}))))

expected_refs = {key: {'path': '/fictional/' + key + '.json', 'sha256': hashlib.sha256(key.encode()).hexdigest()} for key in p['REF_KEYS']}
pins = {value['path']: value['sha256'] for value in expected_refs.values()}
peer = {'schema': 'hol_completed_audit_independent_actual_terminal_review_v1', 'reviewer': 'fictional-independent-peer',
        'recorded_utc': '2030-01-01T00:00:03Z', 'scope': p['SCOPE'], 'blocking_findings': [], 'checked_files': pins, **expected_refs,
        **{key: True for key in ('actual_review_passed', 'full_report_verified', 'full106_receipt_anchors_verified', 'complete_tool_output_verified', 'original_transport_gap_preserved', 'new_audit_tool_terminal_collected')},
        **{key: False for key in ('original_tool_terminal_collected', 'original_parent_exit_reobserved', 'compiler_launch_authorized', 'proof_acceptance', 'full_port_complete')},
        'new_audit_tool_exit_code': 0}
def vp(value):
    return p['validate_actual_peer'](value, expected_refs, pins, '2030-01-01T00:00:02Z')
accept('closed27-fictional-peer-record', lambda: vp(peer))
for key in p['KEYS']:
    refuse('missing-peer-key:' + key, lambda key=key: vp(changed(peer, lambda x: x.pop(key))))
for name, edit in {'root-reviewer': lambda x: x.update(reviewer='root'), 'boolean-zero': lambda x: x.update(new_audit_tool_exit_code=False),
                   'transport-fabrication': lambda x: x.update(original_tool_terminal_collected=True),
                   'compiler-authority': lambda x: x.update(compiler_launch_authorized=True),
                   'extra-peer-pin': lambda x: x['checked_files'].update({'/fictional/extra': 'f' * 64}),
                   'peer-before-capture': lambda x: x.update(recorded_utc='2029-01-01T00:00:00Z')}.items():
    # Preserve the immutable expected pin map separately from each mutation.
    refuse('peer:' + name, lambda edit=edit: vp(changed(peer, edit)))

tree = ast.parse((D / 'supplement.py').read_bytes())
for forbidden in ('open', 'read_bytes', 'read_text', 'write_text', 'write_bytes', 'Popen', 'run', 'system', 'lstat', 'resolve', 'iterdir'):
    assert not any(isinstance(n, ast.Call) and ((isinstance(n.func, ast.Name) and n.func.id == forbidden) or (isinstance(n.func, ast.Attribute) and n.func.attr == forbidden)) for n in ast.walk(tree))
assert not any(isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == 'validate' for n in ast.walk(tree))
checks.append({'name': 'no-io-or-full-validator-dispatch', 'passed': True, 'expected': 'accept'})
print(json.dumps({'schema': 'hol_completed_audit_actual_peer_procedure_pure_tests_v1', 'passed': True,
                  'case_count': len(checks), 'checks': checks, 'actual_runtime_artifacts_read': False,
                  'full_validator_executed': False, 'actual_anchors': None,
                  'compiler_launch_authorized': False, 'proof_acceptance': False, 'full_port_complete': False}, indent=2, sort_keys=True))
