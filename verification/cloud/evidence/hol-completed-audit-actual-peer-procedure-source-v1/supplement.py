"""Pure supplemental checks for a future finite actual review; no I/O or issuer.

These checks supplement, never replace, the fixed post-V2 full validator and
independent canonical before/after file capture. All arguments are retained
metadata supplied only after root authorizes an exact finite input map.
"""
import datetime
import hashlib
import json
import math
from pathlib import PurePosixPath
import re
import shlex

ROOT = '/workspace/conleche-to-hol-rocq'
REPORT_KEYS = set('status full_port_complete port_proof_acceptance historical_registry446_or_stage2_acceptance scope new_source_count prospective_math_prefix_replayed new_command_count exact_closed_exports state_counts new_definitions_observed registry_counts prior242_audit_lines_sha256 prior242_audit_line_count result_sha256 ledger_sha256 producer_sha256 reviewer_sha256 plan_sha256 prior_chain selected_toolchain_frame_sha256 selected_toolchain_installation_inventory_sha256 new_resource_samples terminal_observations all_new_receipt_hashes maximum_sampled_group_rss_bytes minimum_effective_headroom_bytes runtime_seconds runtime_scope source_scope'.split())
POST_SCHEMA = 'hol_remaining100_completed_audit_actual_tool_terminal_collection_v1'
CAPTURE_SCHEMA = 'hol_completed_audit_post_capture_actual_tool_collection_v1'

def need(value, message):
    if not value:
        raise ValueError(message)

def canon(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False)

def same(left, right):
    return canon(left) == canon(right)

def integer(value, minimum=0):
    need(type(value) is int and value >= minimum, 'integer boundary')
    return value

def timestamp(value):
    need(type(value) is str, 'timestamp text')
    moment = datetime.datetime.fromisoformat(value)
    need(moment.utcoffset() == datetime.timedelta(0), 'UTC required')
    return moment

def digest(value):
    need(type(value) is str and re.fullmatch('[0-9a-f]{64}', value) is not None, 'SHA256 required')

def complete_tool_history(collection, argv, envelope, schema):
    """Independent complete-return reconstruction; no persisted-exit inference."""
    need(schema in (POST_SCHEMA, CAPTURE_SCHEMA), 'known tool protocol')
    need(set(collection) == set('schema recorded_utc session_id tool arguments tool_result start collections direct_tool_terminal_collected proof_acceptance full_port_complete'.split()), 'closed11 tool collection')
    need(collection['schema'] == schema and collection['direct_tool_terminal_collected'] is True,
         'actual collected terminal required')
    need(collection['proof_acceptance'] is False and collection['full_port_complete'] is False, 'tool scope')
    start, polls = collection['start'], collection['collections']
    need(set(start) == {'tool', 'arguments', 'tool_result'} and start['tool'] == 'exec_command', 'exact start')
    args = start['arguments']
    need(set(args) <= {'cmd', 'workdir', 'max_output_tokens', 'yield_time_ms', 'tty'} and args['cmd'] == shlex.join(argv)
         and args['workdir'] == ROOT and args.get('tty', False) is False, 'exact argv/cwd/tty')
    integer(args['max_output_tokens'], 1); integer(args['yield_time_ms'], 1)
    need(type(polls) is list, 'complete ordered poll list')
    session = start['tool_result'].get('session_id')
    if session is None:
        need(collection['session_id'] is None and not polls, 'direct terminal lane')
    else:
        integer(session, 1); need(type(collection['session_id']) is int and collection['session_id'] == session, 'same actual session')
    pieces, previous = [], None
    calls = [start, *polls]
    for index, call in enumerate(calls):
        if index:
            need(set(call) == {'tool', 'arguments', 'tool_result', 'recorded_utc'} and call['tool'] == 'write_stdin', 'closed poll')
            at = timestamp(call['recorded_utc']); need(previous is None or previous <= at, 'poll order'); previous = at
            args = call['arguments']
            need(set(args) <= {'session_id', 'chars', 'yield_time_ms', 'max_output_tokens'} and type(args['session_id']) is int
                 and args['session_id'] == session and args.get('chars', '') == '', 'poll identity/input')
            integer(args['yield_time_ms'], 1); integer(args['max_output_tokens'], 1)
        result = call['tool_result']
        need({'chunk_id', 'wall_time_seconds', 'original_token_count', 'output'} <= set(result)
             and set(result) <= {'chunk_id', 'wall_time_seconds', 'original_token_count', 'output', 'session_id', 'exit_code'}, 'complete raw result')
        need(type(result['chunk_id']) is str and bool(result['chunk_id']) and type(result['output']) is str, 'raw chunk/text')
        need(type(result['wall_time_seconds']) in (int, float) and math.isfinite(result['wall_time_seconds']) and result['wall_time_seconds'] >= 0, 'raw elapsed seconds')
        integer(result['original_token_count'])
        if index + 1 < len(calls):
            need('exit_code' not in result and type(result.get('session_id')) is int and result['session_id'] == session, 'nonfinal running return')
        else:
            need(type(result.get('exit_code')) is int and result['exit_code'] == 0 and 'session_id' not in result, 'actual integer-zero terminal')
        pieces.append(result['output'])
    need(all(same(collection[key], calls[-1][key]) for key in ('tool', 'arguments', 'tool_result')), 'top terminal is last actual return')
    need(previous is None or previous <= timestamp(collection['recorded_utc']), 'collection chronology')
    text = ''.join(pieces)
    need(text == canon(envelope) + '\n', 'complete exact envelope bytes')
    return {'call_count': len(calls), 'session_id': session, 'output_bytes': len(text.encode('utf-8')),
            'output_sha256': hashlib.sha256(text.encode('utf-8')).hexdigest()}

def original_receipt_vector(rows, recipes, refs, receipts, requests):
    """All106 metadata anchors/commands; never follow artifact input maps."""
    need(all(type(value) is list and len(value) == 106 for value in (rows, recipes, refs, receipts, requests)), 'exact106 vectors')
    need(len({ref['path'] for ref in refs}) == 106, 'unique original receipt paths')
    previous = None
    for row, recipe, ref, receipt, request in zip(rows, recipes, refs, receipts, requests):
        need(set(ref) == {'path', 'sha256'}, 'closed original receipt ref'); digest(ref['sha256'])
        need(ref['path'] == str(PurePosixPath(row['attempt']) / 'receipt.json') and ref['sha256'] == row['receipt_sha256'], 'ordered receipt descriptor')
        need(row['label'] == recipe['label'] and same(row['command'], recipe['command']), 'recipe order/label')
        for key in ('command', 'cwd', 'executable', 'outputs', 'runner_sha256', 'status'):
            need(same(row[key], receipt[key]), 'row/receipt ' + key)
        for key in ('command', 'cwd', 'executable', 'inputs', 'expected_outputs', 'runner_sha256', 'policy', 'started_utc'):
            need(same(request[key], receipt[key]), 'request/receipt ' + key)
        need(row['inputs_sha256'] == hashlib.sha256(canon(receipt['inputs']).encode()).hexdigest(), 'input metadata digest')
        need(type(receipt['exit_code']) is int and receipt['exit_code'] == 0 and receipt['failure'] is None
             and receipt['status'] == 'command_passed_not_proof_accepted', 'original successful terminal metadata')
        for value in (receipt, request):
            need(value['proof_acceptance'] is False and value['full_port_complete'] is False, 'original metadata scope')
        need(request['status'] == 'not_started' and request['exit_code'] is None and request['failure'] is None, 'original request initial state')
        began, ended = timestamp(receipt['started_utc']), timestamp(receipt['finished_utc'])
        need(began <= ended and (previous is None or previous <= began), 'serial original chronology'); previous = ended
    return {'original_receipts_metadata_checked': 106, 'command_reexecution': False}

def complete_report(report, ledger, contract, plan, refs, receipt_refs, metrics, constants):
    """Independent field-by-field30-key metadata check; no mathematical acceptance."""
    need(set(report) == REPORT_KEYS and len(REPORT_KEYS) == 30, 'exact30 full report')
    need(set(metrics) == {'new_resource_samples', 'maximum_sampled_group_rss_bytes', 'minimum_effective_headroom_bytes', 'runtime_seconds'}, 'four independent resource metrics')
    need(len(receipt_refs) == 106 and ledger['exports'] == contract['exports'] and len(ledger['exports']) == 516, 'full106/exact516 source metadata')
    expected = {'status': 'actual_remaining100_exact516_exports_and_strict_chain_verified', 'scope': constants['scope'],
                'new_source_count': 100, 'prospective_math_prefix_replayed': 342, 'new_command_count': 106, 'exact_closed_exports': 516,
                'result_sha256': refs['producer_result']['sha256'], 'ledger_sha256': refs['producer_ledger']['sha256'],
                'producer_sha256': constants['producer_sha256'], 'reviewer_sha256': constants['auditor_sha256'],
                'plan_sha256': constants['plan_sha256'], 'state_counts': {k: len(v) for k, v in ledger['terms'].items()},
                'registry_counts': {k: len(v) for k, v in ledger['state'].items()},
                'new_definitions_observed': ledger['new_definitions_observed'],
                'prior242_audit_lines_sha256': ledger['prior_audit_lines_sha256'], 'prior242_audit_line_count': ledger['prior_audit_line_count'],
                'all_new_receipt_hashes': [r['sha256'] for r in receipt_refs], 'runtime_scope': constants['runtime_scope'],
                'source_scope': constants['source_scope'], **plan['toolchain_frame'], **metrics}
    for key, value in expected.items():
        need(same(report[key], value), 'full report mismatch: ' + key)
    for key in ('full_port_complete', 'port_proof_acceptance', 'historical_registry446_or_stage2_acceptance'):
        need(report[key] is False, 'report acceptance scope')
    need(report['state_counts'] == {'AXIOM': 3, 'DEFINITION': 1555 + integer(report['new_definitions_observed']), 'REWRITE': 34}, 'definition delta')
    summary = report['terminal_observations']
    need(set(summary) == {'files_sha256', 'paths_sha256', 'trees_sha256', 'file_count', 'path_count', 'tree_count', 'scope'}
         and summary['scope'] == constants['snapshot_scope'], 'finite snapshot scope')
    for key in ('files_sha256', 'paths_sha256', 'trees_sha256'): digest(summary[key])
    for key in ('file_count', 'path_count', 'tree_count'): integer(summary[key], 1)
    prior = report['prior_chain']
    need(set(prior) == {'accepted_command_count', 'resource_samples', *plan['toolchain_frame']}, 'prior-chain scope')
    need(all(prior[k] == h for k, h in plan['toolchain_frame'].items()), 'prior selected frame')
    integer(prior['accepted_command_count'], 1); integer(prior['resource_samples'], 1)
    for key in ('prior242_audit_line_count', 'new_resource_samples', 'minimum_effective_headroom_bytes'): integer(report[key], 1)
    integer(report['maximum_sampled_group_rss_bytes'])
    need(type(report['runtime_seconds']) in (int, float) and math.isfinite(report['runtime_seconds']) and report['runtime_seconds'] >= 0, 'finite runtime')
    return {'report_fields_checked': 30, 'receipt_anchors_checked': 106, 'compiler_launch_authorized': False,
            'proof_acceptance': False, 'full_port_complete': False}
