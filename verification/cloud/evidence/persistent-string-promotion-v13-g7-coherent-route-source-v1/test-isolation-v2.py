"""Focused source-only regression for defensive returned-descriptor isolation."""
import ast
import builtins
import copy
import hashlib
import json
import os
from pathlib import Path
import subprocess

O = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-v13-g7-coherent-route-source-v1')
OLD = 'ae5348ce815ac0c26ea77c87e0ec5f2701eba2aa140cc03daaa2b4dd2bd2a5c2'
NEW = '2c29b08ee103b155864c291d13fa9e70602363e50b714e6bbe248c315ae74397'
checks, checked = [], {}

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def check(ok, name):
    if not ok:
        raise AssertionError(name)
    checks.append(name)

def read(path, expected):
    with path.open('rb') as stream:
        raw = stream.read(16 * 2**20 + 1)
    check(len(raw) <= 16 * 2**20 and sha(raw) == expected, 'bounded authenticated ' + str(path))
    checked[str(path)] = expected
    return raw

old = read(O / 'build.draft01.py', OLD)
new = read(O / 'build.draft02.py', NEW)
a = b"'held_candidate_root': FIXED['held_helper_root'],"
b = b"'held_candidate_root': dict(FIXED['held_helper_root']),"
check(old.count(a) == 1 and old.replace(a, b) == new, 'only defensive returned-root descriptor copy added')
prior_raw = read(O / 'regression.json', '83c917b512d48f1da29cc6faefb9d8430c036077a617b03b95668b7e78739fa5')
prior = json.loads(prior_raw)
actual_raw = (O / 'author-tool-return.json').read_bytes()
actual = json.loads(actual_raw)
check(actual['exit_code'] == 0 and actual['chunk_id'] == '545497', 'actual prior complete author terminal retained')
check(json.loads(actual['output'])['regression_sha256'] == sha(prior_raw), 'actual prior terminal joins398checks95rejections')
checked[str(O / 'author-tool-return.json')] = sha(actual_raw)
scopes = []
for raw in (old, new):
    scope = {'__name__': '_source_only_route_builder'}
    exec(compile(raw, '<held pure route builder>', 'exec'), scope)
    scopes.append(scope)
before, selected = scopes
buffers = {ref['path']: read(Path(ref['path']), ref['sha256']) for ref in selected['FIXED'].values()}
initial_fixed = copy.deepcopy(selected['FIXED'])
held = {role: read(Path(ref['path']), ref['sha256']) for role, ref in prior['held_outputs'].items()}
guard_source = (O / 'test-and-hold.py').read_bytes()
guard_tree = ast.parse(guard_source)
guard_classes = [node for node in guard_tree.body if isinstance(node, ast.ClassDef) and node.name == 'Guarded']
check(len(guard_classes) == 1, 'reuse only prior filesystem/process guard class')
guard_scope = dict(builtins=builtins, os=os, Path=Path, subprocess=subprocess)
exec(compile(ast.Module(body=guard_classes, type_ignores=[]), '<fixture interface guard only>', 'exec'), guard_scope)
with guard_scope['Guarded']():
    baseline = before['build'](buffers)
    before_result_copy = copy.deepcopy(baseline)
    baseline['report']['held_candidate_root']['sha256'] = '0' * 64
    check(before['FIXED']['held_helper_root']['sha256'] == '0' * 64, 'draft01 returned descriptor mutation reproduced in isolated namespace')
    try:
        before['build'](buffers)
    except ValueError as exc:
        old_rejection = {'exception': type(exc).__name__, 'message': str(exc)}
    else:
        raise AssertionError('old namespace mutation did not affect next authentication')
    result = selected['build'](buffers)
    check(result == before_result_copy, 'selected02 first derivation equals original01 result exactly')
    saved = copy.deepcopy(result)
    result['report']['held_candidate_root']['sha256'] = '0' * 64
    result['report']['held_candidate_root']['path'] = '/tmp/fictional-root'
    result['report']['new_helper_context']['helper']['sha256'] = '1' * 64
    result['report']['added_explicit_source_pins'].clear()
    result['report']['predicted_output_content']['helper']['sha256'] = '2' * 64
    result['files'].clear()
    check(selected['FIXED'] == initial_fixed, 'mutating all exposed report maps leaves source authority constants intact')
    repeated = selected['build'](buffers)
    check(repeated == saved, 'fresh selected derivation unchanged after returned-report and files mutation')
    repeated['report']['held_candidate_root'].clear()
    check(selected['build'](buffers) == saved, 'second independent returned-root mutation also isolated')
check(saved['report'] == prior['derivation'], 'selected02 entire derivation report equals prior checked report')
for role, raw in held.items():
    check(saved['files'][selected['TARGETS'][role]] == raw, 'selected02 held output byte-exact ' + role)
for source in saved['files'].values():
    check(type(source) is bytes, 'all held source outputs immutable bytes')
result = {
    'schema': 'promotion_v13_g7_coherent_route_returned_metadata_isolation_regression_v2',
    'selected_builder': {'path': str(O / 'build.draft02.py'), 'sha256': NEW},
    'superseded_builder': {'path': str(O / 'build.draft01.py'), 'sha256': OLD},
    'prior_full_regression': {'path': str(O / 'regression.json'), 'sha256': sha(prior_raw)},
    'prior_check_count': prior['check_count'], 'prior_semantic_rejection_count': prior['rejection_count'],
    'check_count': len(checks), 'checks': checks, 'checked_files': checked,
    'isolated_old_namespace_rejection_after_mutation': old_rejection,
    'all_four_held_outputs_and_derivation_unchanged': True,
    'held_outputs': prior['held_outputs'],
    'selected_source_changed_only_one_defensive_copy': True,
    'returned_metadata_no_longer_aliases_global_descriptor': True,
    'prior_complete95negative_suite_rerun': False,
    'actual_target_writes': False, 'generated_source_or_provider_executed': False,
    'execution_authorization': False, 'runtime_admission': False, 'proof_acceptance': False, 'full_port_complete': False,
}
data = (json.dumps(result, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()
with (O / 'regression-v2.json').open('xb') as stream:
    stream.write(data)
print(json.dumps({'selected_builder_sha256': NEW, 'checks': len(checks), 'prior_checks': prior['check_count'], 'prior_rejections': prior['rejection_count'], 'all_four_held_outputs_unchanged': True, 'regression_sha256': sha(data), 'full_port_complete': False}, sort_keys=True))
