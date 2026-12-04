#!/usr/bin/env python3
"""Independent static32 source/plan/namespace/export review; never starts proof jobs."""
import ast
import contextlib
import datetime
import fcntl
import hashlib
import io
import json
import math
from pathlib import Path
import re
import subprocess
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[4]
CLOUD = ROOT / 'verification/cloud'
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(CLOUD))
sys.dont_write_bytecode = True


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def read(path):
    return json.loads(Path(path).read_text())


plan_path = CLOUD / 'static32-linux-plan-v1.json'
assert sha(plan_path) == '1652bf0ad4339cef0a97b359fa3cd08ecd61eaeaee4ea802d71c995fa7c67e3f'
plan = read(plan_path)
prior_build = Path('/workspace/.proof-native/hol-linux-checked-parts4-v1')
allowed_native = {str(prior_build / 'checked_parts4-result.json'), str(prior_build / 'checked_parts4-ledger.json'),
                  '/workspace/.proof-native/hol-linux-core-build-v3/bootstrap-result.json'}
for row in plan['timing_rationale']['actual_timings']:
    allowed_native.update((row['result'], row['receipt']))


def forbid(event, args):
    if event == 'open' and isinstance(args[0], (str, bytes)):
        path = str(args[0])
        if '/.proof-native/' in path and path not in allowed_native:
            raise AssertionError('active Main or unlisted native evidence read forbidden: ' + path)
    if event in ('subprocess.Popen', 'os.system', 'os.fork', 'os.forkpty', 'os.posix_spawn'):
        raise AssertionError('real process forbidden during source review')


sys.addaudithook(forbid)
import rebuild_hol_static32 as static
import test_hol_static32 as tests

manifest_path = CLOUD / 'evidence/static32-source-review-v1/manifest.json'
assert sha(manifest_path) == '06e5d5da3e5fd3c87e06d0956e412a779c89f7b24fdbde440490dc7dc52a95b2'
manifest = read(manifest_path)
for name, digest in manifest['pins'].items():
    assert sha(ROOT / name) == digest
for name, digest in plan['source_and_helper_pins'].items():
    assert sha(ROOT / name) == digest
assert sha(prior_build / 'checked_parts4-result.json') == static.CHECKED_PARTS4_RESULT_SHA
assert sha(prior_build / 'checked_parts4-ledger.json') == static.CHECKED_PARTS4_LEDGER_SHA
assert sha(static.predecessor_review_path()) == static.PREDECESSOR_ACTUAL_REVIEW_SHA
assert sha(CLOUD / 'hol-checked-parts4-independent-actual-review-v1.json') == 'a679705ef1e241eaf32823c906b01f604611f5fe8d70dbabcd506dcce933d13e'

with contextlib.ExitStack() as stack:
    for obj, attr in ((subprocess, 'Popen'), (subprocess, 'run'), (fcntl, 'flock'), (static.linux_job, 'run')):
        stack.enter_context(patch.object(obj, attr, side_effect=AssertionError('process/runner/lock forbidden')))
    stream = io.StringIO()
    result = unittest.TextTestRunner(stream=stream, verbosity=2).run(unittest.defaultTestLoader.loadTestsFromModule(tests))
    with (HERE / 'tests.log').open('x') as output:
        output.write(stream.getvalue())
    assert result.wasSuccessful() and result.testsRun == 13
    contract, units, sources, expected, provenance, scopes = static.source_contract(CLOUD)
    assert len(units) == 32 and len(sources) == 35 and len(expected) == 137
    checked_contract, four_units, _, _, _, _ = contract
    catalog, rel_units, table_units, _, checked_units, _, _, _, _ = checked_contract
    prior_units = catalog['load_order'][:118] + rel_units + table_units + checked_units + four_units
    assert len(prior_units) == len(set(prior_units)) == 210
    assert not set(prior_units) & set(units)
    available = set(prior_units) | {'Hol_loader', 'Hol_fast'}
    catalog_rows = {row['unit']: row for row in catalog['rows']}
    selection = read(ROOT / 'verification/logs/hol-native-static32-selection-v1.json')
    selected = {row['unit']: row for row in selection['records']}
    source_rows = []
    for unit, planned in zip(units, plan['source_units']):
        path = sources[unit.lower() + '.ml']
        assert sha(path) == selected[unit]['source_sha256'] == catalog_rows[unit]['artifacts']['ml']['sha256']
        assert planned == {'unit': unit, 'source': str(path.relative_to(ROOT)), 'sha256': sha(path),
                           'recorded_compiler_opens': scopes[unit]}
        index = catalog['load_order'].index(unit)
        reconstructed = ['Hol_loader', 'Hol_fast', 'Con_leche'] + [opened for opened in catalog['load_order'][22:index] if opened in available]
        assert scopes[unit] == reconstructed and set(scopes[unit]) <= available
        dependencies = {name for name in selected[unit]['descriptor']['required_initializers'] if not name.startswith('Stdlib')}
        assert dependencies <= available and set(selected[unit]['source_open_dependencies']) <= available
        source_rows.append({'unit': unit, 'sha256': sha(path), 'catalog_index': index,
                            'reconstructed_open_count': len(scopes[unit])})
        available.add(unit)

    auditor = sources['native_static32_export_audit.ml'].read_text()
    bindings = re.findall(r'List\.map \(fun \(name,th\) -> \("([^"\n]+)\." \^ name,th\)\) (\w+)\.(\w+);', auditor)
    assert len(bindings) == 31 and [unit for unit, _, _ in bindings] == [unit for unit in units if unit != 'Source_basis_syntax']
    arrays = {unit: (module, array) for unit, module, array in bindings}
    direct = re.findall(r'"(Source_basis_syntax\.\w+)"\s*,\s*(Source_basis_syntax\.\w+)', auditor)
    assert direct == [('Source_basis_syntax.SOURCE_BASIS_DECLARATIONS', 'Source_basis_syntax.SOURCE_BASIS_DECLARATIONS'),
                      ('Source_basis_syntax.SOURCE_BASIS_NAMES', 'Source_basis_syntax.SOURCE_BASIS_NAMES')]
    names = []
    for unit in units:
        text = sources[unit.lower() + '.ml'].read_text()
        if unit == 'Source_basis_syntax':
            for name, value in direct:
                assert re.search(r'\blet\s+' + re.escape(value.split('.')[1]) + r'\b', text)
                names.append(name)
        else:
            module, array = arrays[unit]
            assert unit == module
            match = re.search(r'\blet\s+' + re.escape(array) + r'\s*=\s*\[(.*?)\];;', text, re.S)
            assert match, unit
            pairs = re.findall(r'"([^"]+)"\s*,\s*([A-Z][A-Z0-9_]*)', match[1])
            assert pairs and all(name == value for name, value in pairs)
            names.extend(unit + '.' + name for name, _ in pairs)
    assert len(names) == len(set(names)) == 137
    assert names == [row['name'] for row in expected] == plan['expected_export_names']
    decoder = CLOUD / 'evidence/hol-independent-review/decode_foundation_expected.py'
    assert sha(decoder) == 'a030ee8d1d950fbad9b9fbd02ba3f8c1876ae2056ca003e63ad9c40fd84e72d1'
    classes = [node for node in ast.parse(decoder.read_text()).body if isinstance(node, ast.ClassDef) and node.name == 'Decoder']
    assert len(classes) == 1
    namespace = {}
    exec(compile(ast.Module(body=classes, type_ignores=[]), str(decoder), 'exec'), namespace)
    sys.setrecursionlimit(10000)
    for row in expected:
        raw = bytes.fromhex(row['conclusion_hex'])
        assert hashlib.sha256(raw).hexdigest() == row['conclusion_sha256'] and row['hypotheses'] == []
        text = raw.decode('ascii')
        parser = namespace['Decoder'](text)
        ty, free, _ = parser.term()
        assert parser.i == len(text) and ty == ('con', 'bool', ()) and not free

    # Regenerate the complete plan in memory, removing only the final file write and print.
    generator_path = CLOUD / 'evidence/static32-source-review-v1/generate-plan.py'
    generator = ast.parse(generator_path.read_text())
    assert isinstance(generator.body[-2], ast.With) and isinstance(generator.body[-1], ast.Expr)
    assert len([node for node in generator.body if isinstance(node, ast.With)]) == 1
    generated = {'__file__': str(generator_path)}
    exec(compile(ast.Module(body=generator.body[:-2], type_ignores=[]), str(generator_path), 'exec'), generated)
    assert generated['plan'] == plan
    assert json.dumps(generated['plan'], indent=2) + '\n' == plan_path.read_text()
    assert len(generated['recipe']) == 38 and [row['seconds'] for row in generated['recipe']] == [90] * 36 + [30, 840]
    assert plan['compile_count'] == 35
    timings = plan['timing_rationale']['actual_timings']
    for row in timings:
        assert sha(row['result']) == row['result_sha256'] and sha(row['receipt']) == row['receipt_sha256']
        prior_result, receipt = read(row['result']), read(row['receipt'])
        assert prior_result['commands'][-1]['receipt_sha256'] == row['receipt_sha256']
        assert receipt['status'] == 'command_passed_not_proof_accepted' and receipt['exit_code'] == 0
        assert receipt['failure'] is None and receipt['elapsed_seconds'] == row['elapsed_seconds']
    rate = max((timings[n + 1]['elapsed_seconds'] - timings[n]['elapsed_seconds']) / size
               for n, size in enumerate((32, 64, 11, 21, 56, 4)))
    projection = timings[-1]['elapsed_seconds'] + 32 * rate
    assert rate == plan['timing_rationale']['largest_measured_seconds_per_added_unit']
    assert projection == plan['timing_rationale']['thirty_two_unit_cumulative_projection_seconds']
    assert max(720, math.ceil(2 * projection / 60) * 60) == static.RUNTIME_SECONDS == 840

for name, digest in manifest['pins'].items():
    assert sha(ROOT / name) == digest
for name, digest in plan['source_and_helper_pins'].items():
    assert sha(ROOT / name) == digest
report = {
    'schema': 'hol_static32_independent_source_review_v1',
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'reviewer': '/root/worker_wait',
    'status': 'frozen_static32_source_plan_exports_namespace_and_resource_recipe_cleared_for_root_scheduling',
    'blocking_findings': [], 'candidate_sha256': sha(CLOUD / 'rebuild_hol_static32.py'),
    'plan_sha256': sha(plan_path), 'source_freeze_sha256': sha(manifest_path),
    'test_source_sha256': sha(CLOUD / 'test_hol_static32.py'),
    'review_script_sha256': sha(Path(__file__)), 'tests_log_sha256': sha(HERE / 'tests.log'),
    'pure_tests_passed': result.testsRun,
    'source_rows': source_rows, 'historical_array_bindings': bindings, 'direct_basis_bindings': direct,
    'export_count': 137, 'historical_expected_conclusions_fully_decoded_well_typed_bool_and_term_closed': True,
    'all_sources_match_original774_catalog_and_selection': True,
    'all_descriptor_initializers_and_explicit_source_opens_available_in_selected_order': True,
    'exact38_command_plan_regenerated_in_memory': True,
    'complete_prior210_link_prefix_then_snapshot_and_exact32_new_sources': True,
    'extra_support_math_sources_or_objects': 0,
    'compiler_namespace_scope': 'Fresh reconstructed ordered available original frontend opens. Source bytes/explicit opens retained; no complete original argv or original namespace identity claim. The plan key recorded_compiler_opens records this new proposal, as its global false claim and reconstruction field explain.',
    'predecessor_anchors': {key: plan[key] for key in ('actual_checked_parts4_result_sha256', 'actual_checked_parts4_ledger_sha256', 'actual_checked_parts4_strict_review_sha256', 'actual_checked_parts4_runtime_receipt_sha256')},
    'independent_checked4_corroboration_sha256': 'a679705ef1e241eaf32823c906b01f604611f5fe8d70dbabcd506dcce933d13e',
    'resource_policy': plan['resource_policy'],
    'resource_rationale': {'anchored_prior_runtime_seconds': timings[-1]['elapsed_seconds'],
                           'worst_measured_seconds_per_added_unit': rate,
                           'projected_seconds': projection, 'doubled_rounded_seconds': 840,
                           'completion_guaranteed': False},
    'reviewed': [
        'Exact result/ledger/strict-review/timing predecessor anchors and full frozen1324 predecessor audit precede build creation.',
        'Historical old auditor binds31 exact arrays and2 explicit basis values;137 unique qualified export names/order/encoding hashes fixed.',
        'Full prior210 process replay occurs before prestate; all32 new units then old export auditor and raw state auditor are linked exactly once.',
        'ML and Python checks preserve ordered prior3 axioms/34 rewrites/definition tail and all prior type/constant entries; all export hypotheses/free variables must be empty.',
        'Full embedded checked4 ledger must equal accepted predecessor; unique final pass marker, exact statements and measured new-definition delta required.',
        'All inherited source/library/object inputs plus new source/provenance and staged sources feed every growing command receipt; inputs are rehashed before each command.',
        'Fresh build required; any command failure/exception leaves failed result, no success or completion claim; runtime estimate authorizes only this finite attempt.',
    ],
    'active_main_build_or_evidence_accessed': False,
    'actual_static32_build_or_evidence_accessed': False,
    'proof_or_compiler_executed': False, 'proof_lock_taken': False,
    'proof_acceptance': False, 'full_port_complete': False,
    'scope': 'Source/fixture readiness only. A successful future actual replay can establish mathematical prefix242; registry324/446 identity, stage2 and full end-to-end correspondence remain unclaimed.',
}
output_path = CLOUD / 'hol-static32-independent-source-review-v1.json'
with output_path.open('x') as output:
    json.dump(report, output, indent=2, sort_keys=True)
    output.write('\n')
for path in HERE.iterdir():
    if path.is_file():
        path.chmod(0o444)
print(json.dumps({'report': str(output_path.relative_to(ROOT)), 'sha256': sha(output_path),
                  'tests_passed': result.testsRun, 'math_sources': 32, 'exports': 137, 'commands': 38}, indent=2))
