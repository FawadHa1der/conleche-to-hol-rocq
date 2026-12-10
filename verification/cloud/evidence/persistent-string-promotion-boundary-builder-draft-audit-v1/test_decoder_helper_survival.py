"""Execute exact decoder composition bodies with explicit routing fixtures.

Unavailable full historical/actual validators are named routing fixtures below.
The Memory byte map, production decoder body, runner_policy and frozen outer
validate_receipt run unchanged. This is not full chain or boundary validation.
"""
import ast
import datetime
import hashlib
import json
from pathlib import Path, PurePosixPath

E = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence')
DRAFT = E / 'persistent-string-promotion-boundary-builder-source-v1'
before_source = (DRAFT / 'attempt04/materialize_boundary.py').read_bytes()
current_source = (DRAFT / 'materialize_boundary.py').read_bytes()
outer_source = (E / 'hol-remaining100-success-portable-outer-source-v1/launcher.py').read_bytes()
guard_source = (E / 'guard-hol-remaining100-completed-audit-v3.py').read_bytes()
fixed_source_buffers = {str(path): path.read_bytes() for path in (
    E / 'hol-remaining100-success-portable-source-v2/worker.py',
    E / 'hol-remaining100-success-preservation-source-v1/launch-recipe.json')}
assert hashlib.sha256(before_source).hexdigest() == '5ef1e9e219b832c0e35794507642145f2f625174084e87e582fce2e0db411c94'
assert hashlib.sha256(outer_source).hexdigest() == 'dfd0c858460f8e733dcf13953a931dbe94e0fb1e6768116646aee34c11dce0f0'
assert hashlib.sha256(guard_source).hexdigest() == '78662532b88691c4624dbd4f79e421cf3078fb819d2d102100dd5e5a4738d902'

def extract(source, names, namespace, assignments=False):
    nodes = [n for n in ast.parse(source).body if (assignments and isinstance(n, ast.Assign)) or
             isinstance(n, ast.FunctionDef) and n.name in names]
    assert {n.name for n in nodes if isinstance(n, ast.FunctionDef)} == names
    exec(compile(ast.Module(body=nodes, type_ignores=[]), '<pinned pure source subset>', 'exec'), namespace)
    return namespace

outer_pure = extract(outer_source, {'require', 'reference', 'validate_receipt'},
                     {'Path': PurePosixPath, 'datetime': datetime, 'json': json}, assignments=True)
guard_pure = extract(guard_source, {'require', 'integer', 'leader', 'timestamp'},
                     {'datetime': datetime})

def run(source):
    B = {'__name__': '_fictional_decoder_composition'}
    exec(compile(source, '<materializer source under review>', 'exec'), B)
    prefix = B['E'] + '/FICTIONAL-decoder-composition-only/'
    values = dict(fixed_source_buffers)
    events = []
    def put(name, value):
        raw = value if type(value) is bytes else B['encode'](value)
        path = prefix + name; values[path] = raw
        return {'path': path, 'sha256': hashlib.sha256(raw).hexdigest()}
    def when(n):
        return '2035-01-01T00:00:%02d+00:00' % n
    payload = put('payload', b'fictional authenticated input')
    pins = {payload['path']: payload['sha256']}
    producer_receipt = put('producer-receipt.json', {'fictional_producer': True})
    producer_outcome = put('producer-outcome.json', {'fictional_producer': True})
    producer_collection = put('producer-collection.json', {'fictional_producer': True})
    producer_manifest = put('producer-manifest.json', {'fictional_producer': True})
    inventory_before = put('inventory-before.json', {'fictional_inventory': True})
    inventory_after = put('inventory-after.json', {'fictional_inventory': True})
    transcript = put('outer-transcript.bin', b'fictional producer transcript')
    source_template = put('source-template.json', {'fictional_template': True})
    base_inventory = put('base-inventory.json', {'fictional_base_inventory': True})
    source_plan = put('source-plan.json', {'fictional_plan': True})
    whole = {'path': prefix + 'archive', 'sha256': 'a'*64, 'bytes': 1}
    decoder_binding = {'producer_receipt': producer_receipt, 'tool_collection': producer_collection,
        'outer_outcome': producer_outcome, 'producer_manifest': producer_manifest, 'archive': whole,
        'inventory_before': inventory_before, 'inventory_after': inventory_after,
        'outer_transcript': transcript}
    decoder_ref = put('decoder-binding.json', decoder_binding)
    output = prefix + 'fictional-output'
    policy = {'timeout_seconds': 1, 'rss_cap_bytes': 1, 'reserve_bytes': 1, 'sampling_seconds': 0.1,
              'lock': '/workspace/.proof-linux/proof.lock'}
    python = {'path': B['PYTHON'], 'sha256': B['PYTHON_SHA']}
    recipe = {'binding': decoder_ref, 'exact_input_sha256': pins,
              'worker': B['ref']('portable_worker'),
              'runner': outer_pure['reference'](outer_pure['RUNNER'], outer_pure['RUNNER_SHA']),
              'worker_command_argv': ['fictional-decoder'], 'expected_output_paths': [output],
              'python': python, 'policy': policy}
    recipe_ref = put('recipe.json', recipe)
    receipt = {'schema': 1, 'runner_sha256': outer_pure['RUNNER_SHA'],
        'scope': 'command execution evidence only', 'command': recipe['worker_command_argv'], 'inputs': pins,
        'exit_code': 0, 'status': 'command_passed_not_proof_accepted',
        'started_utc': when(11), 'finished_utc': when(12), 'proof_acceptance': False, 'full_port_complete': False,
        'leader': {'pid': 101, 'pgrp': 101, 'ppid': 100, 'start_ticks': 22, 'rss_bytes': 0, 'state': 'S'},
        'policy': {k: v for k, v in policy.items() if k != 'lock'}, 'expected_outputs': [output],
        'outputs': {output: 'b'*64}, 'cwd': B['ROOT'], 'executable': python}
    receipt['policy'].update(admission='headroom >= RSS cap + reserve',
        live='headroom >= reserve; summed process-group RSS <= cap',
        warning='sampling is not an allocation reservation or hard cgroup limit')
    receipt_ref = put('decoder-receipt.json', receipt)
    if 'portable_outer_peer' not in B['SOURCES']:
        B['SOURCES'] = {**B['SOURCES'], 'portable_outer_peer': (prefix + 'unavailable-source-peer.json', 'c'*64)}
    activation = {'independent_source_review': B['ref']('portable_outer_peer'),
                  'checked_files': {}, 'issued_utc': when(9)}
    activation_ref = put('activation.json', activation)
    history = {'archive_receipt': producer_receipt, 'archive_outer_outcome': producer_outcome,
               'archive_tool_collection': producer_collection, 'recorded_utc': when(8)}
    history_ref = put('history.json', history)
    outcome = {'schema': 'hol_remaining100_success_portable_outer_outcome_v1',
        'source': B['ref']('portable_outer'), 'recipe': recipe_ref, 'root_disposition': activation_ref,
        'started_utc': when(10), 'finished_utc': when(13), 'receipt_refs': [receipt_ref],
        'all_command_receipts_listed': True, 'unrecorded_child_group_identity': False,
        'error': None, 'runner_exit_code': 0, 'outer_exit_code': 0,
        'later_history_role': 'ordinary_proof_or_audit', 'compiler_launch_authorized': False, 'runner_pid': 100}
    start = {'schema': 'hol_remaining100_success_portable_outer_launch_start_v1',
             'source': outcome['source'], 'recipe': recipe_ref, 'root_disposition': activation_ref}
    job = {'outcome': put('decoder-outcome.json', outcome), 'launch_start': put('decoder-start.json', start),
           'receipt_refs': [receipt_ref]}
    producer_job = {'receipt_refs': [producer_receipt], 'collection': producer_collection, 'outcome': producer_outcome}
    selected = {'verification_session': job, 'preservation_session': producer_job}
    binding = {'preservation_manifest': producer_manifest, 'archive_representation': {'whole': whole}}
    outer = {**outer_pure, 'RECIPE': PurePosixPath(recipe_ref['path']), 'RECIPE_SHA': recipe_ref['sha256'],
             'REVIEW': PurePosixPath(activation_ref['path']), 'HISTORY': PurePosixPath(history_ref['path']),
             'HISTORY_SHA': history_ref['sha256'], 'EXPECTED_INPUT_COUNT': 1}
    outer['validate_disposition'] = lambda *args: events.append('routing fixture: disposition')
    outer['validate_history'] = lambda *args: events.append('routing fixture: history')
    h = {name: guard_pure[name] for name in ('timestamp', 'leader')}
    h['same'] = lambda left, right: type(left) is type(right) and left == right
    w = {'ARCHIVE': PurePosixPath(whole['path']), 'OUTER_TEMPLATE': PurePosixPath(source_template['path']),
         'BASE_INVENTORY': PurePosixPath(base_inventory['path']), 'PLAN': PurePosixPath(source_plan['path']),
         'SOURCE_PINS': {ref['path']: ref['sha256'] for ref in (source_template, base_inventory, source_plan)},
         'FIXED_REFS': ('inventory_before', 'inventory_after', 'producer_manifest'),
         'validate_binding': lambda *args: dict(pins),
         'validate_terminal': lambda *args: events.append('routing fixture: producer terminal'),
         'validate_expected': lambda *args: 1}
    B['portable_pure'] = lambda *args: ({'make_recipe': lambda *args: recipe}, w, {})
    B['portable_outer_pure'] = lambda *args: (outer, h)
    B['portable_source_reviews'] = lambda *args: events.append('routing fixture: source reviews')
    B['portable_collection'] = lambda *args: events.append('routing fixture: decoder collection')
    B['portable_runner_terminal'] = lambda *args: events.append('after unchanged frozen receipt validator')
    B['portable_report_relation'] = lambda *args: events.append('routing fixture: report relation')
    memory = B['Memory']({p: hashlib.sha256(raw).hexdigest() for p, raw in values.items()}, values)
    checked = {'recovery': {'same': h['same']}, 'post': {}}
    try:
        B['portable_decoder_job'](binding, memory, selected, checked, {})
    except Exception as error:
        return {'source_sha256': hashlib.sha256(source).hexdigest(), 'passed_composition_route': False,
                'exception_type': type(error).__name__, 'message': str(error), 'events': events}
    return {'source_sha256': hashlib.sha256(source).hexdigest(), 'passed_composition_route': True, 'events': events}

before = run(before_source)
current = run(current_source)
print(json.dumps({'routing_debug_before': before, 'routing_debug_current': current}, sort_keys=True))
assert before['passed_composition_route'] is False and before['exception_type'] == 'TypeError'
assert 'string indices must be integers' in before['message']
print(json.dumps({'schema': 'draft_decoder_helper_namespace_survival_v1', 'before': before, 'current': current,
 'exact_frozen_receipt_validator_used': True, 'real_finite_memory_used': True,
 'routing_fixtures_used': ['factory and worker providers', 'outer pure provider with unchanged receipt validator',
   'source reviews', 'disposition', 'history', 'producer terminal', 'expected archive metadata',
   'decoder collection', 'runner terminal', 'report relation'],
 'full_chain_validation_executed': False, 'actual_runtime_inputs_read': False,
 'source_review_clearance': False, 'proof_acceptance': False, 'full_port_complete': False}, sort_keys=True))
if not current['passed_composition_route']:
    raise SystemExit(1)
