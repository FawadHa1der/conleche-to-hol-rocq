"""UNEXECUTED pure proposal. No filesystem/process/tool operations or acceptance.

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
RECIPE_SHA = '44cbe0a3ea1437532fb717b9ca4009dedb4fd7060fd21fefbf5e805d149cbd72'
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
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=reject)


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
    for key in ('file_count', 'path_count', 'tree_count'):
        integer(record[key], 1)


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
    require(observation['schema'] == 'hol_remaining100_completed_audit_root_evidence_observation_v1'
            and observation['issuer'] == 'root'
            and observation['all_inputs_reread_unchanged'] is True
            and observation['all_required_memberships_complete'] is True, 'root evidence observation missing')
    no_acceptance(observation)
    for path, data in buffers.items():
        if path != refs['root_evidence_observation']['path']:
            require(observation['input_refs'].get(path) == hashlib.sha256(data).hexdigest(), 'uncaptured supplied bytes')
    for name, expected in {'recipe': RECIPE_SHA, 'auditor': AUDITOR_SHA, 'producer_plan': PLAN_SHA,
                           'source_contract': CONTRACT_SHA, 'resource_helper': RESOURCE_SHA}.items():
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
    combined = raw({'path': stream['path'], 'sha256': stream['sha256']})
    require(integer(stream['byte_count']) == len(combined)
            and base64.b64decode(stream['data'], validate=True) == combined, 'combined stream differs')

    collection = document(refs['tool_collection'])
    require(set(collection) == {'schema', 'issuer', 'recorded_utc', 'calls', 'all_returns_preserved',
                               'output_complete', 'proof_acceptance', 'full_port_complete'}, 'tool collection keys')
    require(collection['schema'] == 'hol_remaining100_completed_audit_tool_collection_v1'
            and collection['issuer'] == 'root' and collection['all_returns_preserved'] is True
            and collection['output_complete'] is True, 'actual complete root tool collection required')
    no_acceptance(collection)
    calls = collection['calls']
    require(type(calls) is list and bool(calls), 'no tool calls')
    argv = capsule['expected_outer_argv']
    require(type(argv) is list and all(type(x) is str for x in argv), 'outer argv shape')
    expected_argv = [recipe['python']['path'], '-I', '-B', '-c', raw(refs['outer_loader']).decode('utf-8'),
                     '--concrete', refs['concrete']['path'], '--concrete-sha256', refs['concrete']['sha256'],
                     '--outer-source-review', refs['outer_source_review']['path'],
                     '--outer-source-review-sha256', refs['outer_source_review']['sha256']]
    require(argv == expected_argv, 'wrong exact outer loader argv')
    session = None
    output = ''
    for index, call in enumerate(calls):
        require(set(call) == {'tool', 'arguments', 'result'}, 'raw tool call keys')
        args, result = call['arguments'], call['result']
        require(type(result['output']) is str and result.get('error') is None, 'tool result error')
        output += result['output']
        if index == 0:
            require(call['tool'] == 'exec_command' and args['cmd'] == shlex.join(argv)
                    and args.get('workdir') == ROOT and args.get('tty', False) is False, 'outer tool dispatch differs')
            session = result.get('session_id')
        else:
            require(call['tool'] == 'write_stdin' and session is not None
                    and args.get('session_id') == session and args.get('chars', '') == '', 'wrong collected session')
        if index < len(calls) - 1:
            integer(session, 1)
            require(result.get('session_id') == session and result.get('exit_code') is None, 'nonterminal call differs')
        else:
            require(type(result.get('exit_code')) is int and result['exit_code'] == 0
                    and result.get('session_id') is None, 'no actual successful terminal return')
    require(output == canon(outcome) + '\n', 'tool stdout is not exact persisted envelope')
    require(same(strict_json(output), outcome), 'tool envelope differs')

    launch, runner = document(refs['launch_start']), document(refs['runner_start'])
    for record, key, pid_key in [(launch, 'launcher_process_identity', 'launcher_pid'),
                                  (runner, 'runner_process_identity', 'runner_pid')]:
        no_acceptance(record)
        identity = record[key]
        pid = integer(record[pid_key], 1)
        fields = identity['raw_proc_stat'][identity['raw_proc_stat'].rfind(')') + 2:].split()
        require(identity['raw_proc_stat'].startswith(str(pid) + ' (') and len(fields) >= 20, 'raw process identity')
        for label, field in [('parent_pid', 1), ('process_group', 2), ('session', 3), ('start_ticks', 19)]:
            require(integer(identity[label], 1) == int(fields[field]), 'process identity field differs')
        require(identity['pid'] == pid and outcome[pid_key] == pid, 'process PID differs')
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
        def json(self, path):
            return strict_json(buffers[str(path)])
        def lines(self, path):
            return iter(buffers[str(path)].decode('utf-8').splitlines(keepends=True))
    resource_samples = functions['verify_resource_evidence'](Retained(), attempt, receipt)
    require(receipt['leader']['ppid'] == runner['runner_pid']
            and receipt['children_peak_scope'] == 'Linux cumulative child rusage for this runner process', 'job parent/rusage scope')
    integer(receipt['children_peak_rss_kib'])

    activation, recovery = document(refs['activation']), document(refs['recovery_certificate'])
    admission, report = document(refs['auditor_admission']), document(refs['auditor_report'])
    no_acceptance(admission)
    require(admission['schema'] == 'hol_remaining100_completed_audit_admission_v2'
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
    for path, h in admission['input_pins'].items():
        require(concrete['expected_input_sha256'].get(path) == h, 'guard input not in runner map')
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
    require(set(report) == set(REPORT_KEYS), 'full auditor report shape')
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
    require(set(report['prior_chain']) == {'accepted_command_count', 'resource_samples', *plan['toolchain_frame']}, 'prior chain shape')
    for key, value in plan['toolchain_frame'].items():
        require(report['prior_chain'][key] == value, 'prior frame differs')
    for key in ('accepted_command_count', 'resource_samples'):
        integer(report['prior_chain'][key], 1)
    for key in ('prior242_audit_line_count', 'new_resource_samples', 'minimum_effective_headroom_bytes'):
        integer(report[key], 1)
    integer(report['maximum_sampled_group_rss_bytes'])
    functions['finite_seconds'](report['runtime_seconds'])
    cli = strict_json(buffers[str(attempt / 'command.log')])
    require(same(cli, {key: report[key] for key in ('status', 'new_command_count', 'exact_closed_exports', 'state_counts', 'runtime_seconds')}), 'auditor CLI summary differs from full report')
    require(utc(activation['issued_utc']) <= utc(admission['recorded_utc']) <= utc(receipt['finished_utc'])
            <= utc(outcome['finished_utc']) <= utc(collection['recorded_utc']) <= utc(observation['finished_utc']), 'terminal chronology differs')
    require(utc(outcome['started_utc']) <= utc(launch['recorded_utc']) <= utc(runner['dispatch_started_utc'])
            <= utc(runner['popen_returned_utc']) <= utc(receipt['started_utc']) <= utc(receipt['finished_utc']), 'dispatch chronology differs')
    return {'schema': 'hol_remaining100_completed_audit_post_validation_result_v1',
            'status': 'retained_terminal_consistency_checked_pending_independent_root_disposition',
            'checked_refs': refs, 'auditor_resource_sample_count': resource_samples,
            'original_transport_gap_preserved': True, 'original_tool_terminal_collected': False,
            'original_parent_exit_reobserved': False, 'root_disposition': None,
            'compiler_launch_authorized': False, 'proof_acceptance': False, 'full_port_complete': False}
