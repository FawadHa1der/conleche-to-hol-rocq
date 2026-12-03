#!/usr/bin/env python3
"""Independent source/recipe and synthetic gate review; no proof tools."""
from pathlib import Path
import datetime
import hashlib
import io
import json
import re
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[4]
CLOUD = ROOT / 'verification/cloud'
HERE = Path(__file__).parent
OUT = HERE / 'base32-source-review-v1.json'
TEST_LOG = HERE / 'base32-synthetic-tests-v1.log'
assert not OUT.exists() and not TEST_LOG.exists()
sys.path.insert(0, str(CLOUD))
import rebuild_hol_base32 as base32
import review_hol_checker5 as review

sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
pins = {
    'rebuild_hol_base32.py': 'c90dfad5f80716df0a95140992f287275b41f7ad2739e294bc74e680748d0ad9',
    'review_hol_checker5.py': 'f632599b9dc9cfcc6cc4d924caa331b1a89027a912ccf5b64e6b07094930405e',
    'base32_prestate.ml': 'd80a901ea5628406a3d49a89ab6808284b35c878ab14c6cf7091cc3d67a93f4f',
    'base32_ledger.ml': '2072cbff6a45c8db49f29fc5ec2e937e459346c3f1d936c4569f7c7a594d6906',
}
for name, digest in pins.items():
    assert sha(CLOUD / name) == digest, name
catalog_path = ROOT / 'verification/logs/hol-native-base774-feasibility-v1.json'
assert sha(catalog_path) == base32.checker.foundation.CATALOG_SHA
catalog = json.loads(catalog_path.read_text())
units = catalog['load_order'][22:54]
assert len(units) == len(set(units)) == 32
rows = {row['unit']: row for row in catalog['rows']}
source_pins = {}
for unit in units:
    path = ROOT / 'hol-light' / (unit.lower() + '.ml')
    assert sha(path) == rows[unit]['artifacts']['ml']['sha256']
    source_pins[str(path.relative_to(ROOT))] = sha(path)
ledger_path = ROOT / 'verification/logs/hol-native-base32-export-ledger-v1.json'
auditor = ROOT / 'verification/logs/hol-native-base32-export-audit-v1.ml'
assert sha(ledger_path) == base32.LEDGER_SHA
assert sha(auditor) == base32.OLD_AUDITOR_SHA
exports = json.loads(ledger_path.read_text())
assert len(exports) == len({row['name'] for row in exports}) == 440
assert {row['name'].split('.', 1)[0] for row in exports} == set(units)
bindings = re.findall(r'List\.map \(fun \(name,th\) -> \("([^"\n]+)\." \^ name,th\)\) (\w+)\.(\w+);', auditor.read_text())
assert len(bindings) == 32
assert [prefix for prefix, _, _ in bindings] == units
assert all(prefix == module for prefix, module, array in bindings)

prefix = Path('/workspace/.proof-native/opam/conleche-linux')
core = Path('/workspace/.proof-native/hol-linux-core-build-v3')
foundation = Path('/workspace/.proof-native/hol-linux-foundation-v1')
checker = Path('/workspace/.proof-native/hol-linux-checker5-v1')
build = Path('/workspace/.proof-native/hol-linux-base32-v1')
core_result = json.loads((core / 'bootstrap-result.json').read_text())
foundation_units = catalog['load_order'][:17]
checker_units = catalog['load_order'][17:22]
recipe = base32.base32_recipe(prefix, core, foundation, checker, build, core_result, foundation_units, units)
assert len(recipe) == 38
assert [row['label'] for row in recipe] == ['compile_Base32_prestate', *['compile_' + unit for unit in units],
                                          'compile_Native_base32_export_audit', 'compile_Base32_ledger',
                                          'link', 'objinfo', 'base32_replay']
assert '-pp' not in recipe[0]['command']
support_path = CLOUD / 'hol-compile-support-manifest-v2.json'
support = json.loads(support_path.read_text())
support_rows = {row['unit']: row for row in support['compile_support_sources']}
for index, unit in enumerate(units):
    command = recipe[index + 1]['command']
    opens = [command[i + 1] for i, arg in enumerate(command) if arg == '-open']
    row = support_rows[unit]
    scope = row['command_line_open_scope']
    ns = support['namespace_scopes'][scope['group']]
    historical_opens = ns['base_opens'] + ns['append_order'][:scope['prior_units_count']]
    assert opens == historical_opens == ['Hol_loader', 'Hol_fast', 'Con_leche', *units[:index]]
    assert hashlib.sha256(json.dumps(opens, separators=(',', ':')).encode()).hexdigest() == row['ordered_opens_json_sha256']
    assert '-pp' in command
objects = [arg for arg in recipe[-3]['command'] if arg.endswith('.cmo')]
expected_objects = [core / (name + '.cmo') for name in ('bignum', 'hol_loader', 'hol_fast', 'native_core_audit')]
expected_objects += [foundation / 'foundation_prestate.cmo']
expected_objects += [foundation / (unit.lower() + '.cmo') for unit in foundation_units]
expected_objects += [foundation / 'native_foundation_export_audit.cmo', foundation / 'foundation_ledger.cmo', checker / 'checker5_prestate.cmo']
expected_objects += [checker / (unit.lower() + '.cmo') for unit in checker_units]
expected_objects += [checker / 'checker5_ledger.cmo', build / 'base32_prestate.cmo']
expected_objects += [build / (unit.lower() + '.cmo') for unit in units]
expected_objects += [build / 'native_base32_export_audit.cmo', build / 'base32_ledger.cmo']
assert objects == list(map(str, expected_objects))
assert recipe[-1]['command'] == [str(prefix / 'bin/ocamlrun'), str(build / 'base32.byte')]
plan_path = CLOUD / 'base32-linux-plan-v1.json'
plan = json.loads(plan_path.read_text())
assert plan['child_recipe'] == recipe
assert not plan['full_port_complete'] and not plan['proof_acceptance'] and not plan['actual_checker5_prerequisite_accepted']
assert [row['unit'] for row in plan['source_units']] == units

gate_checks = []
with tempfile.TemporaryDirectory(prefix='hol-base32-source-review-') as temporary:
    temp = Path(temporary)
    for name in ('prefix', 'core', 'foundation', 'checker'):
        (temp / name).mkdir()
    args = ['base32', '--prefix', str(temp / 'prefix'), '--core-build', str(temp / 'core'),
            '--foundation-build', str(temp / 'foundation'), '--checker5-build', str(temp / 'missing-checker'),
            '--build-dir', str(temp / 'new-base32'), '--evidence', str(temp / 'evidence'), '--execute']
    with mock.patch.object(sys, 'argv', args), mock.patch.object(base32.linux_job, 'run', side_effect=AssertionError('proof job forbidden')) as launch:
        try:
            base32.main()
        except FileNotFoundError:
            gate_checks.append('missing_checker_directory_refused_before_staging')
        else:
            raise AssertionError('missing checker gate did not refuse')
        launch.assert_not_called()
        assert not (temp / 'new-base32').exists() and not (temp / 'evidence').exists()
    args[args.index('--checker5-build') + 1] = str(temp / 'checker')
    with mock.patch.object(sys, 'argv', args), mock.patch.object(base32.checker_review, 'verify_checker5_result', side_effect=ValueError('synthetic invalid predecessor')), mock.patch.object(base32.linux_job, 'run', side_effect=AssertionError('proof job forbidden')) as launch:
        try:
            base32.main()
        except ValueError as error:
            assert str(error) == 'synthetic invalid predecessor'
            gate_checks.append('invalid_checker_result_refused_before_staging')
        else:
            raise AssertionError('invalid checker gate did not refuse')
        launch.assert_not_called()
        assert not (temp / 'new-base32').exists() and not (temp / 'evidence').exists()
    (temp / 'core/bootstrap-result.json').write_text('{}\n')
    valid_boundary = {'status': 'fresh_checker5_exact40_exports_and_state_extension_passed',
                      'full_port_complete': False, 'port_proof_acceptance': False,
                      'historical_registry_identity_claimed': False,
                      'core_build': str(temp / 'core'), 'foundation_build': str(temp / 'foundation'),
                      'prefix': str(temp / 'prefix')}
    cases = [('status', 'not_passed'), ('full_port_complete', True), ('port_proof_acceptance', True),
             ('historical_registry_identity_claimed', True), ('core_build', str(temp / 'wrong-core')),
             ('foundation_build', str(temp / 'wrong-foundation')), ('prefix', str(temp / 'wrong-prefix'))]
    for field, value in cases:
        boundary = dict(valid_boundary)
        boundary[field] = value
        (temp / 'checker/checker5-result.json').write_text(json.dumps(boundary))
        with mock.patch.object(review.foundation_review, 'verify_foundation_result', return_value=({}, {}, [])):
            try:
                review.verify_checker5_result(temp / 'core', temp / 'prefix', temp / 'foundation', temp / 'checker')
            except ValueError as error:
                assert str(error) == 'invalid checker5 acceptance boundary or parent linkage'
                gate_checks.append('checker_receipt_boundary_rejected_' + field)
            else:
                raise AssertionError('invalid predecessor boundary accepted: ' + field)

stream = io.StringIO()
suite = unittest.defaultTestLoader.discover(str(CLOUD), pattern='test_hol_*.py')
result = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
with TEST_LOG.open('x') as output:
    output.write(stream.getvalue())
assert result.wasSuccessful(), stream.getvalue()
report = {
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'reviewer': '/root/worker_wait',
    'status': 'source_recipe_and_synthetic_gate_review_cleared_conditional_on_actual_checker5',
    'reviewed_source_sha256': pins,
    'historical_mathematical_sources': source_pins,
    'historical_export_ledger_sha256': sha(ledger_path),
    'historical_export_auditor_sha256': sha(auditor),
    'historical_catalog_sha256': sha(catalog_path),
    'namespace_manifest_sha256': sha(support_path),
    'conditional_plan_sha256': sha(plan_path),
    'source_count': len(units), 'exact_export_bindings': 440, 'prospective_commands': len(recipe),
    'historical_export_array_bindings': bindings,
    'all32_compiler_open_sequences_match_recovered_historical_namespace': True,
    'runtime_object_order_checked_independently': objects,
    'same_process_order': 'core/foundation audit, checker5 audit, base32 prestate, exact32 sources, original440export audit, closedness/state-extension ledger',
    'synthetic_unittest_count': result.testsRun,
    'synthetic_unittest_log_sha256': sha(TEST_LOG),
    'additional_prelaunch_and_receipt_boundary_checks': gate_checks,
    'checker5_validation_source_review': 'Revalidates actual foundation/core chain, exact5 source/ledger hashes, initial input map, ten exact argv/cwd/output recipes, each request/receipt/evidence/executable/source/toolchain hash, monotonically growing outputs, same-process foundation ledger equality and recorded40export/state ledger equality. No prospective success or status-only gate.',
    'state_preservation_review': 'New executable replays predecessors and records prestate after checker5; requires exact ordered prior axioms/rewrites and definition tail, preserved old type/constant registrations, all440 exact ordered conclusion encodings and empty hypotheses/free variables. Generated definition delta measured from actual before/after registries.',
    'proof_tools_invoked_by_reviewer': False, 'compiler_or_HOL_invoked': False,
    'actual_checker5_or_base32_accepted_by_this_review': False,
    'proof_acceptance': False, 'full_port_complete': False,
    'scope': 'Conditional source clearance only: checker5 is still a real required predecessor. No registry446, stage2, native correspondence or full-port claim.'
}
with OUT.open('x') as output:
    json.dump(report, output, indent=2)
    output.write('\n')
print(json.dumps({'source_count': len(units), 'exports': 440, 'commands': len(recipe),
                  'synthetic_tests': result.testsRun, 'additional_gate_checks': len(gate_checks),
                  'report': str(OUT), 'proof_tools_invoked': False}, indent=2))
