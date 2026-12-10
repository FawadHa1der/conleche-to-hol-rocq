"""Pure retained-byte validator proposal; actual execution is root-owned. No filesystem/process/tool operations or acceptance.

Inputs are root-captured bytes and descriptors, not observations made here.
Independent root capture, actual-review, and fresh absence remain mandatory.
"""
import ast
import base64
import datetime
import hashlib
import json
import math
from pathlib import PurePosixPath as Path
import re
import shlex

ROOT = '/workspace/conleche-to-hol-rocq'
CLOUD = ROOT + '/verification/cloud'
AUDITOR_SHA = '20689f1ac7506fbc8303c5910b103dd73315da8946b51ef9cfd882e8378d5c69'
PRODUCER_SHA = '1852e383b43603108164c4af5525afd8f4b6d0d233d0e562cec87645f4a9f011'
PLAN_SHA = 'ded34f2e5ebca4530f85a2d726be09531d1e3fe101abc5571d471c9652037ca1'
CONTRACT_SHA = '87d4a7cbf637a23906d736ba707cf55305c0e8618833dd1b57b63eec0f8c1abf'
RESOURCE_SHA = 'b114c248e6b30c1b3f8c266684eee692cc1cc1e3e5493b8762dc1308329bd18a'
RECIPE_SHA = '629332842e186ddaf4fd8f42878548f6e8ee55b94a97df2273356722f646862b'
GUARD_SHA = '78662532b88691c4624dbd4f79e421cf3078fb819d2d102100dd5e5a4738d902'
OUTER_SHA = 'ba1c9b98c24761f58095ef3352baa0c56aafd6ed4775ba6a7c811da2edefcdec'
LOADER_SHA = '38e5ddead97859c7c8b71c066e31a796307d248861032c13934fcb3ec30d83ae'
SCOPE = 'Fresh mathematical prefix242 plus 100 unchanged selected sources; not historical registry446, stage2, or full port acceptance.'
SNAPSHOT_SCOPE = 'Finite before/after content, identity and inventory observations; not atomic against concurrent write-and-restore.'
REPORT_KEYS = '''status full_port_complete port_proof_acceptance historical_registry446_or_stage2_acceptance
 scope new_source_count prospective_math_prefix_replayed new_command_count exact_closed_exports state_counts
 new_definitions_observed registry_counts prior242_audit_lines_sha256 prior242_audit_line_count result_sha256
 ledger_sha256 producer_sha256 reviewer_sha256 plan_sha256 prior_chain selected_toolchain_frame_sha256
 selected_toolchain_installation_inventory_sha256 new_resource_samples terminal_observations all_new_receipt_hashes
 maximum_sampled_group_rss_bytes minimum_effective_headroom_bytes runtime_seconds runtime_scope source_scope'''.split()
REF_KEYS = '''recipe binder guard auditor resource_helper producer_plan source_contract concrete activation
 recovery_certificate producer_result producer_ledger tool_collection outer_outcome launch_start runner_start
 outer_launcher outer_loader outer_source_review guard_source_review linux_job_receipt auditor_admission
 auditor_report root_evidence_observation'''.split()


def require(value, message):
    if not value:
        raise ValueError(message)


def canon(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False)


def same(left, right):
    return canon(left) == canon(right)


def strict_json(raw):
    def pairs(rows):
        result = {}
        for key, value in rows:
            require(key not in result, 'duplicate JSON key')
            result[key] = value
        return result
    def reject(value):
        raise ValueError('nonfinite JSON constant ' + value)
    def finite_float(value):
        parsed = float(value)
        require(math.isfinite(parsed), 'nonfinite JSON float')
        return parsed
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=reject, parse_float=finite_float)


def integer(value, minimum=0):
    require(type(value) is int and value >= minimum, 'invalid integer')
    return value


def digest(value):
    require(type(value) is str and re.fullmatch('[0-9a-f]{64}', value), 'invalid SHA256')
    return value


def utc(value):
    value = datetime.datetime.fromisoformat(value)
    require(value.utcoffset() == datetime.timedelta(0), 'UTC timestamp required')
    return value


def no_acceptance(record, fields=('proof_acceptance', 'full_port_complete')):
    require(all(record[key] is False for key in fields), 'acceptance flag changed')


def snapshot_summary(record):
    require(set(record) == {'files_sha256', 'paths_sha256', 'trees_sha256', 'file_count',
                            'path_count', 'tree_count', 'scope'}, 'terminal snapshot shape')
    require(record['scope'] == SNAPSHOT_SCOPE, 'terminal snapshot scope')
    for key in ('files_sha256', 'paths_sha256', 'trees_sha256'):
        digest(record[key])
    for key in ('file_count', 'path_count'):
        integer(record[key], 1)
    integer(record['tree_count'])


def validate(capsule, buffers):
    """Necessary retained-byte checks only; never creates a root disposition."""
    require(set(capsule) == {'schema', 'refs', 'expected_outer_argv'}, 'capsule keys')
    require(capsule['schema'] == 'hol_remaining100_completed_audit_post_inputs_v1', 'capsule schema')
    refs = capsule['refs']
    require(set(refs) == set(REF_KEYS), 'required descriptor set')

    def raw(ref):
        require(type(ref) is dict and set(ref) == {'path', 'sha256'}, 'closed descriptor')
        path = ref['path']
        require(type(path) is str and path.startswith('/') and str(Path(path)) == path
                and '..' not in Path(path).parts, 'canonical absolute descriptor')
        data = buffers[path]
        require(type(data) is bytes and hashlib.sha256(data).hexdigest() == digest(ref['sha256']), 'wrong retained bytes')
        return data

    def document(ref):
        return strict_json(raw(ref))

    for ref in refs.values():
        raw(ref)
    observation = document(refs['root_evidence_observation'])
    require(set(observation) == set('schema issuer started_utc finished_utc input_refs input_observations '
            'directory_membership all_inputs_reread_unchanged all_required_memberships_complete '
            'proof_acceptance full_port_complete'.split()), 'root observation keys')
    require(utc(observation['started_utc']) <= utc(observation['finished_utc']), 'root observation interval')
    require(set(observation['input_refs']) == set(buffers) - {refs['root_evidence_observation']['path']}
            and set(observation['input_observations']) == set(observation['input_refs']), 'finite captured byte closure')
    for path, row in observation['input_observations'].items():
        require(set(row) == {'before', 'after'} and same(row['before'], row['after']), 'changed captured leaf identity')
        identity = row['before']
        require(set(identity) == {'device', 'inode', 'mode', 'nlink', 'size', 'mtime_ns', 'ctime_ns'}, 'leaf identity keys')
        for value in identity.values(): integer(value)
        require(identity['nlink'] == 1 and identity['mode'] & 0o170000 == 0o100000
                and identity['size'] == len(buffers[path]), 'exclusive regular captured leaf')
    require(observation['schema'] == 'hol_remaining100_completed_audit_root_evidence_observation_v1'
            and observation['issuer'] == 'root'
            and observation['all_inputs_reread_unchanged'] is True
            and observation['all_required_memberships_complete'] is True, 'root evidence observation missing')
    no_acceptance(observation)
    for path, data in buffers.items():
        if path != refs['root_evidence_observation']['path']:
            require(observation['input_refs'].get(path) == hashlib.sha256(data).hexdigest(), 'uncaptured supplied bytes')
    for name, expected in {'recipe': RECIPE_SHA, 'auditor': AUDITOR_SHA, 'producer_plan': PLAN_SHA,
                           'source_contract': CONTRACT_SHA, 'resource_helper': RESOURCE_SHA, 'guard': GUARD_SHA,
                           'outer_launcher': OUTER_SHA, 'outer_loader': LOADER_SHA}.items():
        require(refs[name]['sha256'] == expected, 'wrong fixed source ' + name)
    recipe = document(refs['recipe'])
    for name, key in [('binder', 'template_binder'), ('guard', 'guard'), ('auditor', 'auditor')]:
        require(same(refs[name], recipe[key]), 'recipe source descriptor differs')
    binder = {'__name__': '_retained_pure_binder', '__file__': refs['binder']['path']}
    exec(compile(raw(refs['binder']), refs['binder']['path'], 'exec', dont_inherit=True, optimize=0), binder)
    concrete = document(refs['concrete'])
    require(same(concrete, binder['instantiate'](recipe, concrete['bindings'])), 'not exact binder result')
    binding = concrete['bindings']
    for key, name in [('root_activation', 'activation'), ('root_source_review', 'guard_source_review'),
                      ('root_recovery_certificate', 'recovery_certificate'), ('producer_result', 'producer_result'),
                      ('producer_ledger', 'producer_ledger')]:
        require(same(binding[key], refs[name]), 'late binding differs')
    for path, h in concrete['expected_input_sha256'].items():
        require(observation['input_refs'].get(path) == h, 'declared audit input not reobserved')

    outer_dir = recipe['outer_evidence_directory']
    for key, name in [('outer_outcome', 'outer-outcome.json'), ('launch_start', 'launch-start.json'),
                      ('runner_start', 'runner-start.json'), ('tool_collection', 'tool-terminal-collection.json')]:
        require(refs[key]['path'] == outer_dir + '/' + name, 'wrong outer generation path')
    require(refs['auditor_report']['path'] == recipe['report']
            and refs['auditor_admission']['path'] == recipe['audit_directory'] + '/admission.json', 'wrong audit outputs')
    outcome = document(refs['outer_outcome'])
    require(set(outcome) == set('schema status started_utc finished_utc launcher_pid runner_pid runner_exit_code '
            'outer_exit_code concrete outer_source_review activation error runner_combined_output '
            'direct_tool_terminal_collected root_terminal_verification proof_acceptance full_port_complete'.split()), 'outcome shape')
    require(outcome['schema'] == 'hol_remaining100_completed_audit_outer_outcome_v1'
            and outcome['status'] == 'runner_zero_exit_pending_root_verification'
            and outcome['error'] is None and type(outcome['runner_exit_code']) is int
            and outcome['runner_exit_code'] == 0 and type(outcome['outer_exit_code']) is int
            and outcome['outer_exit_code'] == 0, 'runner/outer did not finish successfully')
    no_acceptance(outcome, ('proof_acceptance', 'full_port_complete', 'direct_tool_terminal_collected'))
    require(outcome['root_terminal_verification'] is None, 'wrapper fabricated root verification')
    for key, name in [('concrete', 'concrete'), ('outer_source_review', 'outer_source_review'), ('activation', 'activation')]:
        require(same(outcome[key], refs[name]), 'outcome descriptor differs')
    stream = outcome['runner_combined_output']
    require(set(stream) == {'path', 'exists', 'byte_count', 'sha256', 'encoding', 'data'}
            and stream['exists'] is True and stream['encoding'] == 'base64', 'complete combined stream required')
    require(stream['path'] == outer_dir + '/runner-combined-output.bin', 'wrong combined stream path')
    combined = raw({'path': stream['path'], 'sha256': stream['sha256']})
    require(integer(stream['byte_count']) == len(combined)
            and base64.b64decode(stream['data'], validate=True) == combined
            and base64.b64encode(combined).decode('ascii') == stream['data'], 'combined stream differs')

    argv = capsule['expected_outer_argv']
    expected_argv = [recipe['python']['path'], '-I', '-B', '-c', raw(refs['outer_loader']).decode('utf-8'),
                     '--concrete', refs['concrete']['path'], '--concrete-sha256', refs['concrete']['sha256'],
                     '--outer-source-review', refs['outer_source_review']['path'],
                     '--outer-source-review-sha256', refs['outer_source_review']['sha256']]
    require(argv == expected_argv, 'wrong exact outer loader argv')
    collection = document(refs['tool_collection'])
    validate_collection(collection, argv, outcome)

    launch, runner = document(refs['launch_start']), document(refs['runner_start'])
    require(set(launch) == set('schema started_utc recorded_utc launcher_pid launcher_process_identity concrete '
            'outer_source_review launcher_source activation command_argv cwd proof_acceptance full_port_complete'.split())
            and launch['schema'] == 'hol_remaining100_completed_audit_outer_launch_start_v1', 'launch shape')
    require(set(runner) == set('schema dispatch_started_utc popen_returned_utc recorded_utc launcher_pid runner_pid '
            'runner_process_identity concrete proof_acceptance full_port_complete'.split())
            and runner['schema'] == 'hol_remaining100_completed_audit_runner_start_v1', 'runner start shape')
    require(launch['started_utc'] == outcome['started_utc']
            and same(launch['activation'], refs['activation'])
            and same(launch['outer_source_review'], refs['outer_source_review']), 'launch origin')
    for record, key, pid_key in [(launch, 'launcher_process_identity', 'launcher_pid'),
                                  (runner, 'runner_process_identity', 'runner_pid')]:
        no_acceptance(record)
        identity = record[key]
        require(set(identity) == {'pid', 'parent_pid', 'process_group', 'session', 'start_ticks', 'raw_proc_stat'}, 'control identity keys')
        pid = integer(record[pid_key], 1)
        fields = identity['raw_proc_stat'][identity['raw_proc_stat'].rfind(')') + 2:].split()
        require(identity['raw_proc_stat'].startswith(str(pid) + ' (') and len(fields) >= 20, 'raw process identity')
        for label, field in [('parent_pid', 1), ('process_group', 2), ('session', 3), ('start_ticks', 19)]:
            require(integer(identity[label], 1) == int(fields[field]), 'process identity field differs')
        require(integer(identity['pid'], 1) == pid and integer(outcome[pid_key], 1) == pid, 'process PID differs')
    require(runner['runner_process_identity']['parent_pid'] == launch['launcher_pid']
            and runner['launcher_pid'] == launch['launcher_pid']
            and launch['command_argv'] == concrete['command_argv'] and launch['cwd'] == ROOT
            and same(launch['launcher_source'], refs['outer_launcher'])
            and same(launch['concrete'], refs['concrete']) and same(runner['concrete'], refs['concrete']), 'launch/runner binding')

    summary = strict_json(combined)
    require(set(summary) == {'attempt', 'status', 'failure'} and summary['status'] == 'command_passed_not_proof_accepted'
            and summary['failure'] is None, 'complete runner summary differs')
    attempt = Path(summary['attempt'])
    require(str(attempt.parent) == recipe['job_evidence'] and refs['linux_job_receipt']['path'] == str(attempt / 'receipt.json'), 'wrong attempt')
    receipt = document(refs['linux_job_receipt'])
    evidence = receipt['evidence_files']
    require(set(evidence) == {'request.json', 'admission.json', 'command.log', 'samples.jsonl', 'final-memory.json'}, 'job evidence set')
    for name, h in evidence.items():
        raw({'path': str(attempt / name), 'sha256': h})
    request = strict_json(buffers[str(attempt / 'request.json')])
    request_keys = set('command cwd executable exit_code expected_outputs failure full_port_complete inputs policy proof_acceptance runner_sha256 schema scope started_utc status'.split())
    require(set(request) == request_keys and set(receipt) == request_keys | set('outputs leader elapsed_seconds minimum_headroom_bytes sampled_peak_group_rss_bytes children_peak_rss_kib children_peak_scope finished_utc evidence_files'.split()), 'request/receipt shape')
    require(request['status'] == 'not_started' and request['exit_code'] is None and request['failure'] is None
            and receipt['status'] == summary['status'] and type(receipt['exit_code']) is int
            and receipt['exit_code'] == 0 and receipt['failure'] is None, 'job did not pass')
    for key in request_keys - {'status', 'exit_code', 'failure'}:
        require(same(request[key], receipt[key]), 'request/receipt differs: ' + key)
    no_acceptance(receipt)
    policy = {**recipe['resource_policy'], 'timeout_seconds': 3600.0,
              'admission': 'headroom >= RSS cap + reserve',
              'live': 'headroom >= reserve; summed process-group RSS <= cap',
              'warning': 'sampling is not an allocation reservation or hard cgroup limit'}
    require(type(receipt['schema']) is int and receipt['schema'] == 1 and receipt['scope'] == 'command execution evidence only'
            and receipt['command'] == concrete['guard_command_argv'] and receipt['cwd'] == ROOT
            and same(receipt['policy'], policy) and same(receipt['inputs'], concrete['expected_input_sha256'])
            and same(receipt['executable'], recipe['python']) and receipt['runner_sha256'] == recipe['runner']['sha256']
            and receipt['expected_outputs'] == recipe['expected_output_paths'], 'job request contract differs')
    expected_outputs = {refs[key]['path']: refs[key]['sha256'] for key in ('auditor_admission', 'auditor_report')}
    require(receipt['outputs'] == expected_outputs and set(expected_outputs) == set(recipe['expected_output_paths']), 'wrong two outputs')
    members = observation['directory_membership']
    require(members[str(attempt)] == sorted([*evidence, 'receipt.json'])
            and members[recipe['job_evidence']] == [attempt.name]
            and members[recipe['audit_directory']] == ['admission.json', 'completed-audit.json'], 'extra/missing audit generation member')

    # Reuse only five fixed pure resource functions over in-memory retained bytes.
    resource_tree = ast.parse(raw(refs['resource_helper']))
    names = {'natural', 'finite_seconds', 'memory_headroom', 'process_identity', 'verify_resource_evidence'}
    selected = [node for node in resource_tree.body if isinstance(node, ast.FunctionDef) and node.name in names]
    require({node.name for node in selected} == names, 'missing pure resource function')
    functions = {'Path': Path, 'math': math, 'strict_json_loads': strict_json}
    exec(compile(ast.Module(body=selected, type_ignores=[]), '<fixed-resource-functions>', 'exec'), functions)
    class Retained:
        def file(self, path, expected=None):
            path = str(path)
            expected = expected or observation['input_refs'][path]
            raw({'path': path, 'sha256': expected})
            return expected
        def json(self, path, expected=None):
            self.file(path, expected)
            return strict_json(buffers[str(path)])
        def lines(self, path):
            return iter(buffers[str(path)].decode('utf-8').splitlines(keepends=True))
    resource_samples = functions['verify_resource_evidence'](Retained(), attempt, receipt)
    integer(resource_samples, 1)
    require(receipt['leader']['ppid'] == runner['runner_pid']
            and receipt['children_peak_scope'] == 'Linux cumulative child rusage for this runner process', 'job parent/rusage scope')
    integer(receipt['children_peak_rss_kib'])

    activation, recovery = document(refs['activation']), document(refs['recovery_certificate'])
    admission, report = document(refs['auditor_admission']), document(refs['auditor_report'])
    no_acceptance(admission)
    require(set(admission) == set('schema recorded_utc activation recovery input_pins terminal_input_observations '
            'memory disk_free_bytes final_prior_group_scan resource_policy proof_acceptance full_port_complete'.split()), 'admission keys')
    context, guard_inputs = retained_guard_context(raw(refs['guard']), Retained(), activation, recovery, recipe,
                                     refs, document, raw, observation)
    require(same(admission['recovery'], context), 'full admitted recovery context differs')
    scan = admission['final_prior_group_scan']
    verify_recorded_scan(raw(refs['guard']), scan, context, utc(admission['recorded_utc']))
    require(utc(activation['issued_utc']) <= utc(scan['started_utc']), 'final scan precedes activation')
    require(admission['schema'] == 'hol_remaining100_completed_audit_admission_v3'
            and same(admission['activation'], refs['activation'])
            and same(admission['resource_policy'], recipe['resource_policy'])
            and admission['recovery']['producer_receipt_count'] == 106
            and same(admission['recovery']['producer_result'], refs['producer_result'])
            and same(admission['recovery']['producer_ledger'], refs['producer_ledger'])
            and admission['recovery']['direct_tool_terminal_collected'] is False
            and admission['recovery']['parent_exit_reobserved'] is False
            and admission['recovery']['admission_scope'] == 'independent_read_only_completed_auditor_only', 'admission recovery differs')
    require(functions['memory_headroom'](admission['memory']) >= 9 * 2**30
            and integer(admission['disk_free_bytes']) >= 4 * 2**30, 'guard admission resources')
    snapshot_summary(admission['terminal_input_observations'])
    validate_guard_inputs(admission, guard_inputs, concrete['expected_input_sha256'])
    require(same(activation['recipe'], refs['recipe']) and same(activation['guard'], refs['guard'])
            and same(activation['recovery_certificate'], refs['recovery_certificate']), 'activation origin differs')
    result, ledger = document(refs['producer_result']), document(refs['producer_ledger'])
    plan, contract = document(refs['producer_plan']), document(refs['source_contract'])
    receipts = binding['ordered_receipt_refs']
    require(len(receipts) == len(result['commands']) == 106 and same(receipts, recovery['receipt_refs']), 'full106 origin differs')
    require([row['receipt_sha256'] for row in result['commands']] == [ref['sha256'] for ref in receipts]
            and [str(Path(row['attempt']) / 'receipt.json') for row in result['commands']] == [ref['path'] for ref in receipts]
            and [row['command'] for row in result['commands']] == [row['command'] for row in plan['recipe']], 'ordered106 command chain differs')
    require(result['ledger_sha256'] == refs['producer_ledger']['sha256'] and ledger['exports'] == contract['exports']
            and len(ledger['exports']) == 516 and ledger['embedded_static32_ledger_sha256'] == result['static32_ledger_sha256'], 'ledger/origin/export binding')
    producer_receipts = [document(ref) for ref in receipts]
    producer_samples = 0
    for ref, producer_receipt in zip(receipts, producer_receipts):
        producer_attempt = Path(ref['path']).parent
        require(set(producer_receipt['evidence_files']) == set(evidence), 'producer evidence set')
        for name, h in producer_receipt['evidence_files'].items():
            raw({'path': str(producer_attempt / name), 'sha256': h})
        producer_samples += functions['verify_resource_evidence'](Retained(), producer_attempt, producer_receipt)
    metrics = {'new_resource_samples': producer_samples,
               'maximum_sampled_group_rss_bytes': max(r['sampled_peak_group_rss_bytes'] for r in producer_receipts),
               'minimum_effective_headroom_bytes': min(r['minimum_headroom_bytes'] for r in producer_receipts),
               'runtime_seconds': producer_receipts[-1]['elapsed_seconds']}
    validate_report(report, ledger, plan, refs, receipts, functions['finite_seconds'], metrics)
    cli = strict_json(buffers[str(attempt / 'command.log')])
    require(same(cli, {key: report[key] for key in ('status', 'new_command_count', 'exact_closed_exports', 'state_counts', 'runtime_seconds')}), 'auditor CLI summary differs from full report')
    require(utc(activation['issued_utc']) <= utc(receipt['started_utc']) <= utc(admission['recorded_utc']) <= utc(receipt['finished_utc'])
            <= utc(outcome['finished_utc']) <= utc(collection['recorded_utc']) <= utc(observation['finished_utc']), 'terminal chronology differs')
    require(utc(outcome['started_utc']) <= utc(launch['recorded_utc']) <= utc(runner['dispatch_started_utc'])
            <= utc(receipt['started_utc']) <= utc(receipt['finished_utc']), 'dispatch chronology differs')
    require(utc(runner['dispatch_started_utc']) <= utc(runner['popen_returned_utc']) <= utc(runner['recorded_utc'])
            <= utc(outcome['finished_utc']), 'parent Popen chronology differs')
    require(utc(collection['recorded_utc']) <= utc(observation['started_utc']), 'capture precedes terminal collection')
    return {'schema': 'hol_remaining100_completed_audit_post_validation_result_v2',
            'status': 'retained_terminal_consistency_checked_pending_independent_root_disposition',
            'checked_refs': refs, 'auditor_resource_sample_count': resource_samples,
            'original_transport_gap_preserved': True, 'original_tool_terminal_collected': False,
            'original_parent_exit_reobserved': False, 'root_disposition': None,
            'compiler_launch_authorized': False, 'proof_acceptance': False, 'full_port_complete': False}


def validate_collection(collection, argv, outcome):
    """The existing root collection format; actual returns, never persisted-exit inference."""
    require(set(collection) == set('schema recorded_utc session_id tool arguments tool_result start collections '
            'direct_tool_terminal_collected proof_acceptance full_port_complete'.split()), 'tool collection keys')
    require(collection['schema'] == 'hol_remaining100_completed_audit_actual_tool_terminal_collection_v1'
            and collection['direct_tool_terminal_collected'] is True, 'actual root terminal required')
    no_acceptance(collection)
    start = collection['start']
    require(set(start) == {'tool', 'arguments', 'tool_result'} and start['tool'] == 'exec_command', 'start shape')
    args = start['arguments']
    require(set(args) <= {'cmd', 'workdir', 'max_output_tokens', 'yield_time_ms', 'tty'}
            and args['cmd'] == shlex.join(argv) and args['workdir'] == ROOT
            and args.get('tty', False) is False, 'exact root dispatch required')
    for key in ('max_output_tokens', 'yield_time_ms'):
        integer(args[key], 1)
    polls = collection['collections']
    require(type(polls) is list, 'polls must preserve all returns')
    calls = [start, *polls]
    session = start['tool_result'].get('session_id')
    require((session is None and collection['session_id'] is None and not polls)
            or (integer(session, 1) == integer(collection['session_id'], 1)), 'root session differs')
    output, previous = '', None
    for index, call in enumerate(calls):
        if index:
            require(set(call) == {'tool', 'arguments', 'tool_result', 'recorded_utc'}, 'poll fields')
            instant = utc(call['recorded_utc'])
            require(previous is None or previous <= instant, 'poll chronology')
            previous = instant
            require(call['tool'] == 'write_stdin' and integer(session, 1) == integer(call['arguments']['session_id'], 1)
                    and set(call['arguments']) <= {'session_id', 'chars', 'yield_time_ms', 'max_output_tokens'}
                    and call['arguments'].get('chars', '') == '', 'wrong collected session')
            for key in ('yield_time_ms', 'max_output_tokens'):
                integer(call['arguments'][key], 1)
        result = call['tool_result']
        require(set(result) <= {'chunk_id', 'wall_time_seconds', 'exit_code', 'original_token_count', 'output', 'session_id'}
                and {'chunk_id', 'wall_time_seconds', 'original_token_count', 'output'} <= set(result), 'raw result shape')
        require(type(result['chunk_id']) is str and bool(result['chunk_id']) and type(result['output']) is str,
                'raw tool output metadata')
        require(type(result['wall_time_seconds']) in (int, float) and math.isfinite(result['wall_time_seconds'])
                and result['wall_time_seconds'] >= 0, 'tool elapsed seconds')
        integer(result['original_token_count'])
        output += result['output']
        if index < len(calls) - 1:
            require(integer(result.get('session_id'), 1) == integer(session, 1) and 'exit_code' not in result,
                    'unexpected terminal before final collection')
        else:
            require(type(result.get('exit_code')) is int and result['exit_code'] == 0
                    and 'session_id' not in result, 'no successful actual terminal return')
    last = calls[-1]
    for key in ('tool', 'arguments', 'tool_result'):
        require(same(collection[key], last[key]), 'top terminal is not last preserved return')
    require(previous is None or previous <= utc(collection['recorded_utc']), 'collection predates final poll')
    require(output == canon(outcome) + '\n' and same(strict_json(output), outcome), 'tool stdout differs from exact persisted envelope')
    return output


def guard_functions(source):
    """Only checked constants and named pure functions; no import, main, scan or file access.

    The original reference() performs filesystem checks. Here the explicitly named
    retained_reference substitute checks captured bytes. Root's separately reviewed
    capture must establish canonical ancestors/leaf identity; this is not that capture.
    """
    require(hashlib.sha256(source).hexdigest() == GUARD_SHA, 'guard extraction pin')
    names = {'require', 'integer', 'timestamp', 'missing_collection_timestamp', 'false_flags', 'leader',
             'identity_key', 'parse_observation', 'exact', 'validate_absence', 'validate_missing_collection',
             'validate_peer', 'verify_receipt', 'verify_later_jobs', 'validate_recovery'}
    tree = ast.parse(source)
    selected = [node for node in tree.body if isinstance(node, ast.Assign)
                or isinstance(node, ast.FunctionDef) and node.name in names]
    require({node.name for node in selected if isinstance(node, ast.FunctionDef)} == names, 'pure guard closure')
    scope = {'Path': Path, 'datetime': datetime, 're': re}
    exec(compile(ast.Module(body=selected, type_ignores=[]), '<checked-pure-guard-subset>', 'exec'), scope)
    def retained_reference(snapshot, ref, expected_path=None):
        require(type(ref) is dict and set(ref) == {'path', 'sha256'}, 'retained reference fields')
        path = ref['path']
        require(type(path) is str and path.startswith('/') and str(Path(path)) == path and '..' not in Path(path).parts,
                'retained canonical path')
        require(expected_path is None or path == str(expected_path), 'retained reference location')
        digest(ref['sha256'])
        return snapshot.json(path, ref['sha256'])
    scope['reference'] = retained_reference
    return scope


def retained_guard_context(source, snapshot, activation, recovery, recipe, refs, document, raw, observation):
    pure = guard_functions(source)
    snapshot = TrackedSnapshot(snapshot)
    # Exactly the explicit guard.main / validate_activation accesses outside recovery.
    for name in ('activation', 'recipe', 'guard', 'guard_source_review', 'producer_plan', 'recovery_certificate'):
        snapshot.file(refs[name]['path'], refs[name]['sha256'])
    pure['exact'](activation, 'schema issuer one_shot serial_slot_assigned all_jobs_since_recovery_listed issued_utc '
                  'recipe guard root_source_review recovery_certificate baseline_activation producer_plan fresh_absence '
                  'resource_policy report proof_acceptance full_port_complete', 'retained activation')
    require(activation['schema'] == 'hol_remaining100_completed_audit_root_activation_v3'
            and activation['issuer'] == 'root', 'activation authority')
    require(all(activation[key] is True for key in ('one_shot', 'serial_slot_assigned', 'all_jobs_since_recovery_listed')),
            'activation completeness')
    no_acceptance(activation)
    for key, name in [('recipe', 'recipe'), ('guard', 'guard'), ('root_source_review', 'guard_source_review'),
                      ('producer_plan', 'producer_plan'), ('recovery_certificate', 'recovery_certificate')]:
        require(same(activation[key], refs[name]), 'activation descriptor differs')
    require(same(activation['baseline_activation'], {'path': str(pure['BASE_GATE']), 'sha256': pure['BASE_GATE_SHA']})
            and same(activation['resource_policy'], recipe['resource_policy']) and activation['report'] == recipe['report'],
            'activation origin/policy/report')
    guard_review, outer_review = document(refs['guard_source_review']), document(refs['outer_source_review'])
    for review, schema in [(guard_review, 'hol_remaining100_completed_audit_root_source_review_v3'),
                           (outer_review, 'hol_remaining100_completed_audit_outer_root_source_review_v2')]:
        require(review['schema'] == schema and review['issuer'] == 'root' and review['source_review_passed'] is True
                and review['blocking_findings'] == [], 'source review required')
        no_acceptance(review, ('proof_acceptance', 'full_port_complete', 'execution_authorization'))
        require(utc(review['recorded_utc']) <= utc(activation['issued_utc']), 'review after activation')
        for path, h in review['checked_files'].items():
            raw({'path': path, 'sha256': h})
    for path, h in guard_review['checked_files'].items():
        snapshot.file(path, h)
    require(set(outer_review) == set('schema issuer recorded_utc source_review_passed blocking_findings checked_files '
            'independent_source_review execution_authorization proof_acceptance full_port_complete'.split()), 'outer review shape')
    for name in ('outer_launcher', 'recipe', 'binder', 'guard', 'guard_source_review', 'outer_loader'):
        require(outer_review['checked_files'].get(refs[name]['path']) == refs[name]['sha256'], 'outer review omitted source')
    for pin in [refs['recipe'], refs['guard'], *({'path': p, 'sha256': h} for p, h in recipe['pure_helper_pins'].items())]:
        require(guard_review['checked_files'].get(pin['path']) == pin['sha256'], 'guard review omitted source')
    require(outer_review['checked_files'].get(outer_review['independent_source_review']['path'])
            == outer_review['independent_source_review']['sha256'], 'outer peer omitted')
    context = pure['validate_recovery'](snapshot, recovery, document(refs['producer_plan']), same, strict_json)
    require(same(recovery['independent_recovery_review'], document(refs['concrete'])['bindings']['independent_recovery_review']),
            'recovery peer differs from binder')
    absence_ref = activation['fresh_absence']
    absence = snapshot.json(absence_ref['path'], absence_ref['sha256'])
    pure['validate_absence'](absence, context['leaders'], context['required_absent_pids'],
                            utc(context['certificate_utc']), utc(activation['issued_utc']), same)
    for name, h in pure['PURE_PINS'].items():
        snapshot.file(str(pure['CLOUD'] / (name + '.py')), h)
    return context, snapshot.files


def verify_recorded_scan(source, scan, context, latest):
    require(set(scan) == set('started_utc finished_utc groups observations members errors disappeared'.split()), 'scan shape')
    value = {**scan, 'schema': 'hol_remaining100_completed_audit_root_absence_v3', 'leaders': context['leaders'],
             'proof_acceptance': False, 'full_port_complete': False}
    guard_functions(source)['validate_absence'](value, context['leaders'], context['required_absent_pids'],
                                                utc(context['certificate_utc']), latest, same)


def validate_report(report, ledger, plan, refs, receipts, finite_seconds, metrics):
    """Full report checks shared with fictional pure refusal fixtures."""
    require(set(report) == set(REPORT_KEYS), 'full auditor report shape')
    require(set(metrics) == {'new_resource_samples', 'maximum_sampled_group_rss_bytes',
                            'minimum_effective_headroom_bytes', 'runtime_seconds'}, 'exact resource metrics')
    for key, value in metrics.items():
        require(same(report[key], value), 'full106 resource metric differs: ' + key)
    expected = {'status': 'actual_remaining100_exact516_exports_and_strict_chain_verified',
                'scope': SCOPE, 'new_source_count': 100, 'prospective_math_prefix_replayed': 342,
                'new_command_count': 106, 'exact_closed_exports': 516,
                'result_sha256': refs['producer_result']['sha256'], 'ledger_sha256': refs['producer_ledger']['sha256'],
                'producer_sha256': PRODUCER_SHA, 'reviewer_sha256': AUDITOR_SHA, 'plan_sha256': PLAN_SHA,
                'state_counts': {key: len(rows) for key, rows in ledger['terms'].items()},
                'registry_counts': {key: len(rows) for key, rows in ledger['state'].items()},
                'new_definitions_observed': ledger['new_definitions_observed'],
                'prior242_audit_lines_sha256': ledger['prior_audit_lines_sha256'],
                'prior242_audit_line_count': ledger['prior_audit_line_count'],
                'all_new_receipt_hashes': [ref['sha256'] for ref in receipts], **plan['toolchain_frame'],
                'runtime_scope': 'Pinned exact env -i/OCaml/preprocessor command chain and recorded process-group samples; not independent tracing of every exec, unsampled peak, or resource reservation.',
                'source_scope': '100 unchanged selected sources; first96 filtered historical opens, last4 historical implicit/literal opens. No old CMI/CMO reuse for the100 new sources.'}
    for key, value in expected.items():
        require(same(report[key], value), 'full report field differs: ' + key)
    no_acceptance(report, ('full_port_complete', 'port_proof_acceptance', 'historical_registry446_or_stage2_acceptance'))
    require(report['state_counts'] == {'AXIOM': 3, 'DEFINITION': 1555 + integer(report['new_definitions_observed']), 'REWRITE': 34}, 'definition/state delta differs')
    snapshot_summary(report['terminal_observations'])
    integer(report['terminal_observations']['tree_count'], 1)
    require(set(report['prior_chain']) == {'accepted_command_count', 'resource_samples', *plan['toolchain_frame']}, 'prior chain shape')
    for key, value in plan['toolchain_frame'].items():
        require(report['prior_chain'][key] == value, 'prior frame differs')
    for key in ('accepted_command_count', 'resource_samples'):
        integer(report['prior_chain'][key], 1)
    for key in ('prior242_audit_line_count', 'new_resource_samples', 'minimum_effective_headroom_bytes'):
        integer(report[key], 1)
    integer(report['maximum_sampled_group_rss_bytes'])
    finite_seconds(report['runtime_seconds'])


class TrackedSnapshot:
    """Fresh map for only the guard's reads, separate from the broader capture."""
    def __init__(self, retained):
        self.retained = retained
        self.files = {}
    def file(self, path, expected=None):
        path = str(path)
        h = self.retained.file(path, expected)
        digest(h)
        require(path not in self.files or self.files[path] == h, 'tracked digest conflict')
        self.files[path] = h
        return h
    def json(self, path, expected=None):
        self.file(path, expected)
        return self.retained.json(path, expected)


def validate_guard_inputs(admission, expected, concrete_inputs):
    require(type(expected) is dict and bool(expected) and same(admission['input_pins'], expected),
            'admission is not the exact guard-accessed map')
    summary = admission['terminal_input_observations']
    snapshot_summary(summary)
    require(type(summary['file_count']) is int and summary['file_count'] == len(expected)
            and summary['files_sha256'] == hashlib.sha256(canon(expected).encode()).hexdigest(),
            'guard final file-map snapshot differs')
    # Guard metadata validation never calls Snapshot.tree(); finish retains an empty tree map.
    require(type(summary['tree_count']) is int and summary['tree_count'] == 0
            and summary['trees_sha256'] == hashlib.sha256(b'{}').hexdigest(), 'guard final tree map differs')
    for path, h in expected.items():
        require(concrete_inputs.get(path) == h, 'guard input not in runner map')
