"""Finite source/metadata assertions; no preserver/guard/runner invocation."""
import ast
import hashlib
import json
from pathlib import Path

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT/'verification/cloud'
HERE = CLOUD/'evidence/native-conagua-failure-preservation-request-v4'
REQUEST = CLOUD/'native-conagua-failure-preservation-request-v4.json'
CANDIDATE = CLOUD/'native-conagua-failure-preservation-launch-candidate-v4.json'
GUARD = HERE/'guard-program-v4.py'
SOURCE = CLOUD/'preserve_native_conagua_failure_v4.py'
RUNNER = CLOUD/'linux_job.py'
checked = {}
assertions = []


def read(path, expected=None):
    path = Path(path)
    assert path.is_relative_to(CLOUD)
    raw = path.read_bytes()
    hashed = hashlib.sha256(raw).hexdigest()
    if expected is not None:
        assert hashed == expected, str(path)
    checked[str(path)] = hashed
    return raw


def check(name, value):
    assert value, name
    assertions.append(name)


request = json.loads(read(REQUEST, '3d302442e126a3d9783235eeb08ca0fec17d2843439f3b62fbe82f4d24f54986'))
candidate = json.loads(read(CANDIDATE, '231b9bab430dfca476dba6cd09b586c0928afbb821e56b2c85ba35e2e1672bb4'))
guard_raw = read(GUARD, 'e46835eb0f83aa677a6127ca2072d4153399af081e10cd02db5bac120a3d7984')
preparation = json.loads(read(HERE/'source-preparation.json', 'b300c7dff47be0724600c599bde5966355463fd6232ff90bae29feba7c9449f1'))
source_raw = read(SOURCE, '1df64db44e02dbdcc1623926e10e109823126c3371ceaf89cd0c08d75639dc5b')
source_ast = ast.parse(source_raw, filename=str(SOURCE))
read(RUNNER, 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6')
for path, expected in preparation['checked_files'].items():
    read(path, expected)
# Execute only selected source expressions and the three demonstrably pure lexical
# functions, never import the module or Observer/run/terminal_gate/inventory/guard.
names = {'ROOT', 'CLOUD', 'SELF_SOURCE', 'PROOF', 'PROJECT', 'OUTPUT', 'ATTEMPT',
         'PYTHON_ALIAS', 'PYTHON_TARGET', 'CONTROL_SUFFIXES', 'EVIDENCE_CONTROL_DIRECTORIES',
         'FLAGS', 'FAILURE_FLAGS', 'REF_KEYS', 'FAILURE_ANCHORS'}
selected = [node for node in source_ast.body if
            (isinstance(node, ast.Assign) and all(isinstance(t, ast.Name) and t.id in names for t in node.targets)) or
            (isinstance(node, ast.FunctionDef) and node.name in {'require', 'absolute', 'source_scope'})]
scope = {'Path': Path}
exec(compile(ast.Module(body=selected, type_ignores=[]), '<pure-source-scope>', 'exec'), scope)
flags = scope['FAILURE_FLAGS']
check('exact request schema and mandatory inactive authorization literal',
      request['schema'] == 'native_conagua_failed_attempt_preservation_request_v4' and
      request['authorization'] == 'root_authorized_readonly_failed_attempt_after_collected_exit1_and_group_absence')
check('exact request field set, including four false flags',
      set(request) == {'schema', 'authorization', 'preserver_sha256', 'references', 'extra_controls', 'output_directory', *flags})
check('all four acceptance flags false in request, candidate and preparation',
      all(row.get(key) is False for row in (request, candidate, preparation) for key in flags))
check('exact twelve anchors copied from pinned frozen source',
      len(request['references']) == 12 and set(request['references']) == scope['REF_KEYS'] and
      {key: row['sha256'] for key, row in request['references'].items()} == scope['FAILURE_ANCHORS'])
for key, suffix, base in [('receipt', 'receipt.json', 'ATTEMPT'), ('phase', 'phase.json', 'OUTPUT'),
                          ('artifacts', 'artifacts.json', 'OUTPUT'), ('build_log', 'build.log', 'OUTPUT'),
                          ('freshness_log', 'freshness.log', 'OUTPUT'), ('worker_command_log', 'command.log', 'ATTEMPT')]:
    check('selected native path: '+key, request['references'][key]['path'] == str(scope[base]/suffix))
check('exact selected original outer log', request['references']['outer_log']['path'] ==
      str(scope['PROOF']/'cloud-bootstrap/native-conagua-default-v1.log'))
expected_extras = {
    str(CLOUD/'evidence/native-conagua-failure-preserver-source-v4/source-freeze.json'),
    str(CLOUD/'NATIVE_CONAGUA_FAILURE_PRESERVATION_V4.md'),
    str(CLOUD/'native-conagua-failure-preserver-independent-source-review-v4.json'),
    str(CLOUD/'native-conagua-failure-preserver-root-source-review-v4.json'),
}
check('minimal finite extra controls are source-freeze, contract, peer and root only',
      set(request['extra_controls']) == expected_extras)
for path, expected in request['extra_controls'].items():
    read(path, expected)
paths = [REQUEST, GUARD, CANDIDATE, SOURCE, RUNNER,
         *map(Path, request['extra_controls']),
         *(Path(row['path']) for row in request['references'].values())]
check('all request/reference/extra/recipe paths pass pure frozen source scope',
      all(scope['source_scope'](path) == path for path in paths))
destination = str(CLOUD/'evidence/native-conagua-default-failure-preservation-v4')
check('fixed V4 output path; no actual absence claim',
      request['output_directory'] == candidate['output_directory'] == destination and
      candidate['source_only_observations']['actual_destination_absence_checked'] is False)
check('candidate explicitly unactivated',
      candidate['status'] == 'source_candidate_not_authorized_or_launched' and
      candidate['actual_execution_authorized'] is False and candidate['actual_preservation_invoked'] is False)
check('request and guard hashes bind exact written bytes',
      candidate['request'] == {'path': str(REQUEST), 'sha256': checked[str(REQUEST)]} and
      candidate['guard'] == {'path': str(GUARD), 'sha256': checked[str(GUARD)]})
guard = guard_raw.decode()
guard_ast = ast.parse(guard, filename=str(GUARD))
guard_values = {n.targets[0].id: ast.literal_eval(n.value) for n in guard_ast.body
                if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name)
                and n.targets[0].id in ('allowed', 'expected_python', 'expected_python_sha')}
check('guard has exactly two pinned scripts and pinned absolute canonical Python',
      guard_values == {'allowed': {str(RUNNER): checked[str(RUNNER)], str(SOURCE): checked[str(SOURCE)]},
                      'expected_python': '/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12',
                      'expected_python_sha': 'fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'})
check('guard hashes and executes same raw script buffer without runpy or a second script read',
      guard.count('raw = script.read_bytes()') == 1 and
      'hashlib.sha256(raw).hexdigest() != sys.argv[2]' in guard and
      'exec(compile(raw, str(script), "exec", dont_inherit=True, optimize=0), namespace)' in guard and
      'runpy' not in guard and 'sys.path.insert' not in guard)
check('guard requires isolated environment, no user site, no optimization and no bytecode',
      all(x in guard for x in ('sys.flags.isolated', 'sys.flags.ignore_environment', 'sys.flags.no_user_site',
                               'sys.flags.optimize != 0', 'sys.dont_write_bytecode')))
child = [guard_values['expected_python'], '-I', '-B', '-c', guard, str(SOURCE), checked[str(SOURCE)],
         '--specification', str(REQUEST), '--specification-sha256', checked[str(REQUEST)]]
check('child uses exact guarded pinned preserver and request', candidate['child_command_argv'] == child)
inputs = candidate['command_inputs_sha256']
check('finite inputs contain pinned Python, runner, preserver, request, guard, and four extras only',
      set(inputs) == {guard_values['expected_python'], str(RUNNER), str(SOURCE), str(REQUEST), str(GUARD), *expected_extras})
check('repository command input hashes match exact finite source checks',
      all(checked[path] == expected for path, expected in inputs.items() if path != guard_values['expected_python']) and
      inputs[guard_values['expected_python']] == guard_values['expected_python_sha'])
outputs = [destination+'/'+name for name in ('inventory-before.json', 'preservation-scope.json',
                                            'inventory-after.json', 'archive-manifest.json')]
command = [guard_values['expected_python'], '-I', '-B', '-c', guard, str(RUNNER), checked[str(RUNNER)],
           '--cwd', str(ROOT), '--evidence', '/workspace/.proof-native/native-conagua-failure-preservation-jobs-v4',
           '--timeout', '3600', '--rss-gib', '2', '--reserve-gib', '7', '--lock', '/workspace/.proof-linux/proof.lock']
for path in sorted([*inputs, str(CANDIDATE)]):
    command.extend(['--input', path])
for path in outputs:
    command.extend(['--output', path])
command.extend(['--', *child])
check('complete argv exactly reconstructs unchanged runner, policy, finite input/output list and guarded child',
      candidate['command_argv'] == command and candidate['expected_outputs'] == outputs)
check('candidate itself is runner input with subsequent-review self-hash binding',
      str(CANDIDATE) in command and str(CANDIDATE) not in inputs and 'self-hash cycle' in candidate['self_input_binding'])
policy = candidate['resource_policy']
check('root proposed 2 GiB/3600 s/7 GiB and 9 GiB memory/16 GiB disk minima',
      policy['rss_cap_bytes'] == 2*1024**3 and policy['timeout_seconds'] == 3600 and
      policy['reserve_bytes'] == 7*1024**3 and policy['minimum_headroom_bytes'] == 9*1024**3 and
      policy['minimum_disk_free_bytes'] == 16*1024**3 and policy['sampling_seconds'] == 0.1)
check('serial scheduling remains unresolved, parent-reported session only',
      candidate['scheduling_observation']['prefix_preparation_session_id'] == 28530 and
      candidate['scheduling_observation']['exit_collected_by_preparer'] is False and
      'Deferred exclusively' in candidate['scheduling_observation']['latest_serial_predecessor_binding'])
check('outer and preserver lock scopes separated without inner jobs',
      candidate['lock_scope']['outer_linux_job_acquires_shared_lock'] is True and
      candidate['lock_scope']['preserver_acquires_lock'] is False and
      candidate['lock_scope']['preserver_starts_inner_jobs'] is False)
failed = candidate['failed_native_contract']
check('original failed schema retained; no invented successful outputs/final memory/audit',
      failed['original_outer_exit_code'] == 1 and failed['original_runner_status'] == 'command_failed' and
      failed['original_receipt_has_outputs'] is False and failed['original_receipt_has_final_memory'] is False and
      failed['successful_native_audit_requested'] is False and failed['original_runner_receipt_rewritten'] is False)
check('no actual runtime/resource/path/archive observations claimed',
      all(candidate['source_only_observations'][name] is False for name in
          ('native_tree_or_payload_hashed', 'native_tree_walked', 'current_prefix_or_installed_python_read',
           'process_table_read', 'actual_destination_absence_checked', 'actual_resource_admission_performed',
           'actual_request_executed', 'actual_archive_created', 'proof_job_or_lock_invoked')))
report = {'schema': 'native_conagua_failure_preservation_request_source_assertions_v4',
          'status': 'source_assertions_passed_no_actual_execution',
          'assertion_count': len(assertions), 'assertions': assertions, 'checked_files': checked,
          'runtime_anchor_payloads_rehashed': False, 'preserver_imported_or_invoked': False,
          'only_frozen_pure_lexical_scope_extracted': True, 'guard_or_runner_executed': False,
          'actual_execution_authorized': False, 'actual_preservation_invoked': False,
          'process_table_or_current_prefix_read': False, 'proof_job_or_lock_invoked': False, **flags}
with (HERE/'source-assertions.json').open('x') as out:
    json.dump(report, out, indent=2, sort_keys=True)
    out.write('\n')
print(json.dumps({'assertions': len(assertions), 'checked_source_metadata_files': len(checked),
                  'status': report['status']}, sort_keys=True))
