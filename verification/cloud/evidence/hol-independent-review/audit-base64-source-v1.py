#!/usr/bin/env python3
"""Independent base64 source review plus read-only actual base32 corroboration."""
from pathlib import Path
import datetime
import hashlib
import io
import json
import math
import re
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[4]
CLOUD = ROOT / 'verification/cloud'
HERE = Path(__file__).parent
OUT = HERE / 'base64-source-review-v1.json'
LOG = HERE / 'base64-synthetic-tests-v1.log'
assert not OUT.exists() and not LOG.exists()
sys.path.insert(0, str(CLOUD))
import rebuild_hol_base64 as base64
import review_hol_base32 as review

sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
pins = {
    'rebuild_hol_base64.py': '8385edc373f4660fb963c5ce99b30d49af89ef6162da0b05baa949316181434a',
    'review_hol_base32.py': '17b581a2f6c8758a4f13c79fffe735a691261aa5a34e00513a587c82351caf78',
    'base64_prestate.ml': 'd80a901ea5628406a3d49a89ab6808284b35c878ab14c6cf7091cc3d67a93f4f',
    'base64_ledger.ml': '23828430fa634f1db184846adbfbdb98174fb039019692bccdf9effec6e3e099',
    'test_hol_base64.py': '5d5902706d5088174479ca1cdeb06a1e1965a7465f366fa1b8db2a3eab426888',
    'rebuild_hol_base32.py': 'c90dfad5f80716df0a95140992f287275b41f7ad2739e294bc74e680748d0ad9',
    'review_hol_checker5.py': 'f632599b9dc9cfcc6cc4d924caa331b1a89027a912ccf5b64e6b07094930405e',
    'linux_job.py': 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6',
}
for name, digest in pins.items():
    assert sha(CLOUD / name) == digest, name
catalog_path = ROOT / 'verification/logs/hol-native-base774-feasibility-v1.json'
assert sha(catalog_path) == base64.base32.checker.foundation.CATALOG_SHA
catalog = json.loads(catalog_path.read_text())
foundation_units = catalog['load_order'][:17]
prior_units = catalog['load_order'][22:54]
units = catalog['load_order'][54:118]
assert len(units) == len(set(units)) == 64
rows = {row['unit']: row for row in catalog['rows']}
source_pins = {}
for unit in units:
    path = ROOT / 'hol-light' / (unit.lower() + '.ml')
    assert sha(path) == rows[unit]['artifacts']['ml']['sha256']
    source_pins[str(path.relative_to(ROOT))] = sha(path)
ledger_path = ROOT / 'verification/logs/hol-native-base64-export-ledger-v1.json'
auditor = ROOT / 'verification/logs/hol-native-base64-export-audit-v2.ml'
assert sha(ledger_path) == base64.LEDGER_SHA
assert sha(auditor) == base64.OLD_AUDITOR_SHA
exports = json.loads(ledger_path.read_text())
assert len(exports) == len({row['name'] for row in exports}) == 419
assert {row['name'].split('.', 1)[0] for row in exports} == set(units)
bindings = re.findall(r'List\.map \(fun \(name,th\) -> \("([^"\n]+)\." \^ name,th\)\) (\w+)\.(\w+);', auditor.read_text())
assert len(bindings) == 63
assert [name for name, _, _ in bindings] == [u for u in units if u != 'Source_universes']
assert all(name == module for name, module, _ in bindings)
for unit, _, array in bindings:
    assert re.search(r'\blet\s+' + re.escape(array) + r'\b', (ROOT / 'hol-light' / (unit.lower() + '.ml')).read_text()), (unit, array)
assert ('Source_quot_execution', 'Source_quot_execution', 'source_quot_execution_theorems') in bindings
universe_exports = [row['name'] for row in exports if row['name'].startswith('Source_universes.')]
assert universe_exports == ['Source_universes.SOURCE_UNIVERSES', 'Source_universes.SOURCE_CONCRETE_KERNEL_SOUND']
for name in universe_exports:
    assert '"' + name + '",' + name in auditor.read_text()

prefix = Path('/workspace/.proof-native/opam/conleche-linux')
core = Path('/workspace/.proof-native/hol-linux-core-build-v3')
foundation = Path('/workspace/.proof-native/hol-linux-foundation-v1')
checker = Path('/workspace/.proof-native/hol-linux-checker5-v1')
prior = Path('/workspace/.proof-native/hol-linux-base32-v1')
build = Path('/workspace/.proof-native/hol-linux-base64-v1')
core_result = json.loads((core / 'bootstrap-result.json').read_text())
recipe = base64.base64_recipe(prefix, core, foundation, checker, prior, build, core_result, foundation_units, prior_units, units)
assert len(recipe) == 70
assert [r['label'] for r in recipe] == ['compile_Base64_prestate', *['compile_' + u for u in units],
                                      'compile_Native_base64_export_audit', 'compile_Base64_ledger', 'link', 'objinfo', 'base64_replay']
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
    assert opens == ns['base_opens'] + ns['append_order'][:scope['prior_units_count']]
    assert opens == ['Hol_loader', 'Hol_fast', 'Con_leche', *prior_units, *units[:index]]
    assert hashlib.sha256(json.dumps(opens, separators=(',', ':')).encode()).hexdigest() == row['ordered_opens_json_sha256']
    assert '-pp' in command
prior_recipe = base64.base32.base32_recipe(prefix, core, foundation, checker, prior, core_result, foundation_units, prior_units)
expected_objects = [p for p in prior_recipe[-3]['command'] if p.endswith('.cmo')]
expected_objects += [str(build / 'base64_prestate.cmo')]
expected_objects += [str(build / (u.lower() + '.cmo')) for u in units]
expected_objects += [str(build / 'native_base64_export_audit.cmo'), str(build / 'base64_ledger.cmo')]
objects = [p for p in recipe[-3]['command'] if p.endswith('.cmo')]
assert objects == expected_objects
assert recipe[-1]['command'] == [str(prefix / 'bin/ocamlrun'), str(build / 'base64.byte')]
assert [r['seconds'] for r in recipe] == [90] * 68 + [30, 480]
plan_path = CLOUD / 'base64-linux-plan-v1.json'
plan = json.loads(plan_path.read_text())
assert plan['child_recipe'] == recipe
assert not plan['full_port_complete'] and not plan['proof_acceptance']
assert [r['unit'] for r in plan['source_units']] == units
for row in plan['source_units']:
    assert row['sha256'] == source_pins[row['source']]
    assert row['historical_required_initializers'] == rows[row['unit']]['descriptor']['required_initializers']
for path, expected in plan['input_pins'].items():
    assert sha(ROOT / path) == expected
timing = plan['runtime_policy']
for row in timing['actual_replay_measurements']:
    assert sha(row['receipt']) == row['receipt_sha256']
    receipt = json.loads(Path(row['receipt']).read_text())
    assert receipt['status'] == 'command_passed_not_proof_accepted' and receipt['exit_code'] == 0 and receipt['failure'] is None
    assert receipt['elapsed_seconds'] == row['elapsed_seconds']
    assert receipt['sampled_peak_group_rss_bytes'] == row['sampled_peak_group_rss_bytes']
measurements = {r['phase']: r for r in timing['actual_replay_measurements']}
delta = measurements['base32']['elapsed_seconds'] - measurements['checker5']['elapsed_seconds']
projection = measurements['base32']['elapsed_seconds'] + 2 * delta
assert timing['observed_32_source_increment_seconds'] == delta
assert timing['64_source_linear_projection_total_seconds'] == projection
assert math.ceil(2 * projection / 60) * 60 == timing['replay_timeout_seconds'] == 480
assert timing['rss_cap_bytes'] == 1024 ** 3 and timing['effective_headroom_reserve_bytes'] == 7 * 1024 ** 3

gate_checks = []
with tempfile.TemporaryDirectory(prefix='hol-base64-source-review-') as temporary:
    temp = Path(temporary)
    for name in ('prefix', 'core', 'foundation', 'checker', 'base32'):
        (temp / name).mkdir()
    args = ['base64', '--prefix', str(temp / 'prefix'), '--core-build', str(temp / 'core'),
            '--foundation-build', str(temp / 'foundation'), '--checker5-build', str(temp / 'checker'),
            '--base32-build', str(temp / 'missing-base32'), '--build-dir', str(temp / 'base64'),
            '--evidence', str(temp / 'evidence'), '--execute']
    with mock.patch.object(sys, 'argv', args), mock.patch.object(base64.linux_job, 'run', side_effect=AssertionError('proof job forbidden')) as launch:
        try:
            base64.main()
        except FileNotFoundError:
            gate_checks.append('missing_base32_directory_refused_before_staging')
        else:
            raise AssertionError('missing base32 not refused')
        launch.assert_not_called()
        assert not (temp / 'base64').exists() and not (temp / 'evidence').exists()
    args[args.index('--base32-build') + 1] = str(temp / 'base32')
    with mock.patch.object(sys, 'argv', args), mock.patch.object(review, 'verify_base32_result', side_effect=ValueError('synthetic rejected base32')), mock.patch.object(base64.linux_job, 'run', side_effect=AssertionError('proof job forbidden')) as launch:
        try:
            base64.main()
        except ValueError as error:
            assert str(error) == 'synthetic rejected base32'
            gate_checks.append('invalid_base32_result_refused_before_staging')
        else:
            raise AssertionError('invalid base32 not refused')
        launch.assert_not_called()
        assert not (temp / 'base64').exists() and not (temp / 'evidence').exists()
    (temp / 'core/bootstrap-result.json').write_text('{}\n')
    boundary = {'status': 'fresh_base32_exact440_exports_and_state_extension_passed',
                'full_port_complete': False, 'port_proof_acceptance': False, 'historical_registry_identity_claimed': False,
                'core_build': str(temp / 'core'), 'foundation_build': str(temp / 'foundation'),
                'checker5_build': str(temp / 'checker'), 'prefix': str(temp / 'prefix')}
    cases = [('status', 'not_passed'), ('full_port_complete', True), ('port_proof_acceptance', True),
             ('historical_registry_identity_claimed', True), ('core_build', '/wrong/core'),
             ('foundation_build', '/wrong/foundation'), ('checker5_build', '/wrong/checker'), ('prefix', '/wrong/prefix')]
    for field, value in cases:
        changed = dict(boundary)
        changed[field] = value
        (temp / 'base32/base32-result.json').write_text(json.dumps(changed))
        with mock.patch.object(review.checker_review, 'verify_checker5_result', return_value=({}, {}, [])):
            try:
                review.verify_base32_result(temp / 'core', temp / 'prefix', temp / 'foundation', temp / 'checker', temp / 'base32')
            except ValueError as error:
                assert str(error) == 'invalid base32 acceptance boundary or predecessor linkage'
                gate_checks.append('base32_invalid_boundary_rejected_' + field)
            else:
                raise AssertionError('invalid boundary accepted: ' + field)

stream = io.StringIO()
with mock.patch.object(base64.linux_job, 'run', side_effect=AssertionError('proof job forbidden')), \
     mock.patch.object(base64.linux_job.fcntl, 'flock', side_effect=AssertionError('proof lock forbidden')), \
     mock.patch.object(base64.linux_job.subprocess, 'Popen', side_effect=AssertionError('child process forbidden')):
    suite = unittest.defaultTestLoader.discover(str(CLOUD), pattern='test_hol_*.py')
    outcome = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
    assert outcome.wasSuccessful(), stream.getvalue()
    # This is an actual read-only corroboration, not a new HOL/compiler run.
    previous, actual_ledger, receipts = review.verify_base32_result(core, prefix, foundation, checker, prior)
LOG.write_text(stream.getvalue())
assert len(receipts) == 38 and len(actual_ledger['exports']) == 440
assert {k: len(v) for k, v in actual_ledger['terms'].items()} == {'AXIOM': 3, 'DEFINITION': 1050, 'REWRITE': 34}
assert sha(prior / 'base32-result.json') == plan['base32_result_sha256']
assert sha(prior / 'base32-ledger.json') == plan['base32_ledger_sha256']
for name, digest in pins.items():
    assert sha(CLOUD / name) == digest, name
report = {
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status': 'base64_source_review_cleared_with_actual_base32_predecessor_corroborated_read_only',
    'reviewed_source_sha256': pins, 'review_script_sha256': sha(__file__),
    'historical_mathematical_sources': source_pins, 'historical_export_ledger_sha256': sha(ledger_path),
    'historical_export_auditor_sha256': sha(auditor), 'historical_catalog_sha256': sha(catalog_path),
    'namespace_manifest_sha256': sha(support_path), 'reviewed_plan_sha256': sha(plan_path),
    'source_count': 64, 'exact_export_bindings': 419, 'prospective_commands': 70,
    'all64_compiler_open_sequences_match_recovered_historical_namespace': True,
    'historical_export_array_bindings': bindings, 'explicit_universe_bindings': universe_exports,
    'runtime_object_order_checked': objects, 'replay_timeout_seconds': 480,
    'timeout_rationale': 'Actual linked checker5/base32 receipt durations; project 64 new sources as twice observed 32-source increment, double total for uncertainty, round upward to minute; no termination claim.',
    'synthetic_unittest_count': outcome.testsRun, 'synthetic_log_sha256': sha(LOG),
    'additional_prelaunch_and_receipt_boundary_checks': gate_checks,
    'actual_base32_readonly_corroboration': {
        'result_sha256': sha(prior / 'base32-result.json'), 'ledger_sha256': sha(prior / 'base32-ledger.json'),
        'commands_verified': len(receipts), 'exact_exports': len(actual_ledger['exports']),
        'state_terms': {k: len(v) for k, v in actual_ledger['terms'].items()},
        'new_definitions_observed': actual_ledger['new_definitions_observed'],
        'same_process_checker5_and_foundation_preserved': True,
        'receipt_sha256': [row['receipt_sha256'] for row in previous['commands']],
    },
    'compiler_or_HOL_invoked_by_reviewer': False, 'proof_lock_acquired_by_reviewer': False,
    'actual_base64_executed': False, 'proof_acceptance': False, 'full_port_complete': False,
    'scope': 'Base64 source clearance and actual base32 read-only corroboration only; no registry446/stage2/native correspondence/full-port claim',
}
OUT.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({k: report[k] for k in ('status', 'source_count', 'exact_export_bindings', 'prospective_commands', 'synthetic_unittest_count', 'actual_base64_executed')}))
