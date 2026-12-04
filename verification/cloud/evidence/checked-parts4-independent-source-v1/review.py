#!/usr/bin/env python3
"""Independent null-anchor candidate review; fake/pure tests only."""
from contextlib import ExitStack
from pathlib import Path
import datetime
import fcntl
import hashlib
import io
import json
import subprocess
import sys
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
OUT = Path(__file__).resolve().parent
ROOT = OUT.parents[3]
CLOUD = ROOT / 'verification/cloud'
sys.path.insert(0, str(CLOUD))
import rebuild_hol_checked_parts4 as candidate
import test_hol_checked_parts4 as tests
import linux_job

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

manifest_path = CLOUD / 'evidence/checked-parts4-source-candidate-v1/manifest.json'
manifest = json.loads(manifest_path.read_text())
pins = manifest['pins']
for name, digest in pins.items():
    assert sha(ROOT / name) == digest, name
assert pins['verification/cloud/rebuild_hol_checked_parts4.py'] == 'ad2a15679dc121fa67d86e3c7b3f117fe83fd6f9c5886e0193b189a5d31f0c6b'
assert pins['verification/cloud/checked-parts4-linux-candidate-plan-v1.json'] == '7debacd8ab0729e1b7111f651630308a75a9053a459a260becbc6c32baaf85ca'
for name in ('rebuild_hol_checked_parts4.py', 'test_hol_checked_parts4.py', 'checked_parts4_prestate.ml', 'checked_parts4_ledger.ml'):
    assert (CLOUD / name).read_bytes() == (manifest_path.parent / (name + '.frozen')).read_bytes(), name
plan_path = CLOUD / 'checked-parts4-linux-candidate-plan-v1.json'
plan = json.loads(plan_path.read_text())
for key in ('checked_parts56_result_sha256', 'checked_parts56_ledger_sha256', 'runtime_timeout_seconds', 'launch_argv'):
    assert plan[key] is None, key
assert candidate.CHECKED_PARTS56_RESULT_SHA is candidate.CHECKED_PARTS56_LEDGER_SHA is candidate.RUNTIME_SECONDS is None
contract, units, sources, expected, provenance, scopes = candidate.source_contract(CLOUD)
assert len(units) == 4 and len(sources) == 7 and len(expected) == 9
assert [row['name'] for row in expected] == plan['expected_export_names']
for path, digest in plan['source_and_helper_pins'].items():
    assert sha(ROOT / path) == digest, path
for row in plan['source_units']:
    assert row['recorded_compiler_opens'] == scopes[row['unit']]
    assert sha(ROOT / row['source']) == row['sha256']
prior_units = contract[0]['load_order'][:118] + contract[1] + contract[2] + contract[4]
assert len(prior_units) == len(set(prior_units)) == 206
assert not (set(prior_units) & set(units))
proof = ROOT.parent / '.proof-native'
prefix = proof / 'opam/conleche-linux'
core = proof / 'hol-linux-core-build-v3'
paths = [proof / name for name in ('hol-linux-foundation-v1', 'hol-linux-checker5-v1', 'hol-linux-base32-v1',
    'hol-linux-base64-v1', 'hol-linux-relational11-v1', 'hol-linux-table21-v1',
    'hol-linux-checked-parts56-v1', 'hol-linux-checked-parts4-v1')]
# Read only the already-established core metadata. No checked_parts56 result,
# runtime log, object or receipt is opened anywhere in this review script.
core_result = json.loads((core / 'bootstrap-result.json').read_text())
recipe = candidate.checked_parts4_recipe(prefix, core, *paths, core_result, contract, units, scopes)
assert recipe == plan['recipe_with_unset_runtime_budget_not_executable']
assert len(recipe) == 10 and sum(row['label'].startswith('compile_') for row in recipe) == 7
assert [row['seconds'] for row in recipe] == [90] * 8 + [30, None]
assert plan['resource_policy'] == {'rss_cap_bytes': 1024 ** 3, 'reserve_bytes': 7 * 1024 ** 3,
    'compile_link_seconds': 90, 'metadata_seconds': 30, 'runtime_seconds': None}

class IndependentGuards(unittest.TestCase):
    def test_malformed_result_anchors_fail_before_io(self):
        for bad in (None, '', True, 12, 'g' * 64, 'A' * 64, '1' * 63):
            with self.subTest(bad=bad), patch.object(candidate, 'CHECKED_PARTS56_RESULT_SHA', bad), \
                 patch.object(candidate, 'CHECKED_PARTS56_LEDGER_SHA', '2' * 64), \
                 patch.object(candidate, 'RUNTIME_SECONDS', 90), \
                 patch.object(candidate.linux_job, 'sha', side_effect=AssertionError('no file hashing')) as hashes:
                with self.assertRaises(ValueError):
                    candidate.verify_predecessor(*([Path('/fake')] * 9))
                hashes.assert_not_called()

    def test_invalid_budget_fails_main_before_path_resolution(self):
        flags = ('prefix', 'core-build', 'foundation-build', 'checker5-build', 'base32-build', 'base64-build',
                 'relational11-build', 'table21-build', 'checked-parts56-build', 'build-dir', 'evidence')
        argv = ['fake'] + [part for flag in flags for part in ('--' + flag, '/fake')] + ['--execute']
        for bad in (None, 0, -1, True, 2.5, '90'):
            with self.subTest(bad=bad), patch.object(candidate, 'CHECKED_PARTS56_RESULT_SHA', '1' * 64), \
                 patch.object(candidate, 'CHECKED_PARTS56_LEDGER_SHA', '2' * 64), \
                 patch.object(candidate, 'RUNTIME_SECONDS', bad), patch.object(sys, 'argv', argv), \
                 patch.object(Path, 'resolve', side_effect=AssertionError('no resolution')) as resolve, \
                 patch.object(Path, 'mkdir', side_effect=AssertionError('no creation')) as mkdir:
                with self.assertRaisesRegex(ValueError, 'runtime budget'):
                    candidate.main()
                resolve.assert_not_called()
                mkdir.assert_not_called()

    def test_wrong_actual_hash_refuses_before_validator(self):
        with patch.object(candidate, 'CHECKED_PARTS56_RESULT_SHA', '1' * 64), \
             patch.object(candidate, 'CHECKED_PARTS56_LEDGER_SHA', '2' * 64), \
             patch.object(candidate, 'RUNTIME_SECONDS', 90), \
             patch.object(candidate.linux_job, 'sha', return_value='0' * 64), \
             patch.object(candidate.checked_review, 'verify_checked_parts56_result', side_effect=AssertionError('no dispatch')) as verify:
            with self.assertRaisesRegex(ValueError, 'wrong actual checked_parts56'):
                candidate.verify_predecessor(*([Path('/fake')] * 9))
            verify.assert_not_called()

    def test_valid_fake_binding_dispatches_strict_full_validator(self):
        args = [Path('/fake') / str(i) for i in range(9)]
        def fake_sha(path):
            if str(path).endswith('checked_parts56-result.json'):
                return '1' * 64
            if str(path).endswith('checked_parts56-ledger.json'):
                return '2' * 64
            return candidate.PREDECESSOR_REVIEW_SHA
        with patch.object(candidate, 'CHECKED_PARTS56_RESULT_SHA', '1' * 64), \
             patch.object(candidate, 'CHECKED_PARTS56_LEDGER_SHA', '2' * 64), \
             patch.object(candidate, 'RUNTIME_SECONDS', 90), \
             patch.object(candidate.linux_job, 'sha', side_effect=fake_sha), \
             patch.object(candidate.checked_review, 'verify_checked_parts56_result', return_value='strict-sentinel') as verify:
            self.assertEqual(candidate.verify_predecessor(*args), 'strict-sentinel')
            verify.assert_called_once_with(*args)

    def test_old_registry_removal_and_embedded_state_mutation_rejected(self):
        original = tests.fixture()
        bad = original.replace('CLOUD_CHECKED_PARTS4_TYPE\t0\t62\t0', '')
        with self.assertRaises(ValueError):
            candidate.audit_log(bad, tests.EXPECTED, tests.PREVIOUS)
        changed = json.loads(json.dumps(tests.PREVIOUS))
        changed['terms']['DEFINITION'][0]['conclusion_encoding'] += 'altered'
        with self.assertRaisesRegex(ValueError, 'same-process checked_parts56'):
            candidate.audit_log(original, tests.EXPECTED, changed)

    def test_candidate_remains_null_after_fake_tests(self):
        self.assertIsNone(candidate.CHECKED_PARTS56_RESULT_SHA)
        self.assertIsNone(candidate.CHECKED_PARTS56_LEDGER_SHA)
        self.assertIsNone(candidate.RUNTIME_SECONDS)

suite = unittest.TestSuite([unittest.defaultTestLoader.loadTestsFromModule(tests),
                           unittest.defaultTestLoader.loadTestsFromTestCase(IndependentGuards)])
output = io.StringIO()
with ExitStack() as stack:
    forbidden = [stack.enter_context(patch.object(obj, name, side_effect=AssertionError('forbidden execution or proof lock')))
                 for obj, name in ((subprocess, 'Popen'), (subprocess, 'run'), (fcntl, 'flock'), (linux_job, 'run'))]
    result = unittest.TextTestRunner(stream=output, verbosity=2).run(suite)
    for call in forbidden:
        call.assert_not_called()
with (OUT / 'tests.log').open('x') as stream:
    stream.write(output.getvalue())
assert result.wasSuccessful(), output.getvalue()
for name, digest in pins.items():
    assert sha(ROOT / name) == digest, name
report = {
 'schema': 1, 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'reviewer': '/root/worker_wait', 'status': 'null_anchor_source_candidate_cleared_only_not_launch_ready',
 'driver_sha256': pins['verification/cloud/rebuild_hol_checked_parts4.py'],
 'plan_sha256': sha(plan_path), 'scope_sha256': sha(CLOUD / 'hol-checked-parts4-linux-candidate-v1.md'),
 'manifest_sha256': sha(manifest_path), 'review_script_sha256': sha(__file__), 'tests_log_sha256': sha(OUT / 'tests.log'),
 'tests_passed': result.testsRun, 'independent_tests': 6, 'candidate_tests': 13,
 'source_units': plan['source_units'], 'expected_export_names': plan['expected_export_names'],
 'prospective_prior_math_prefix': 206, 'prospective_result_math_prefix': 210,
 'source_contract_and_recipe_recomputed_exactly': True, 'command_count': 10, 'compiles': 7,
 'resource_policy': plan['resource_policy'], 'anchors_and_runtime_are_none': True,
 'manual_review': [
  'All four source bytes and historical nine statement encodings are pinned; old compiler-open order is recovered from exact successful historical command receipts. Complete old argv/object identity is not claimed.',
  'Source import/runtime descriptors and compile scopes close over the projected206 prior prefix plus earlier cohort units. No extra mathematical support source/object is added.',
  'The link retains the entire predecessor executable object prefix; new prestate follows its final audit, then four mathematical units, original export auditor, and new state auditor.',
  'The launch contract rejects missing/malformed result/ledger anchors and missing/non-integer/non-positive runtime budget before path resolution, directory creation, hashing or runner entry.',
  'A future bound version must verify the exact predecessor result/ledger/validator hashes and invoke the full checked_parts56 receipt/source/state/toolchain chain validator, not trust a pass marker.',
  'Runtime audit reparses the complete embedded checked_parts56 process transcript and compares the entire resulting ledger, including inherited table21 and prior cohorts.',
  'Every exported theorem must have exact name/order/statement and empty hypotheses/free term variables; old large-proposition source-only hypothesis checks are not relied on.',
  'The actual new definition delta is measured; ordered axioms/rewrites and the full prior definition tail, plus all old type/constant entries, are preserved.',
  'The fixed 1GiB sampled group RSS cap and7GiB reserve,90s compile/link and30s metadata policy match the reviewed pattern; cumulative runtime is intentionally unknown and unset.',
 ],
 'findings': [],
 'not_authorized_by_this_review': ['No launch of this null-anchor candidate.',
    'No inferred checked_parts56 result, ledger hash or runtime cap.',
    'No historical registry446 identity, stage2 or full-port claim.'],
 'required_next': ['Wait for terminal checked_parts56 evidence and full independent actual audit.',
    'Preserve this candidate; separately version/freeze a binding change with actual result/ledger anchors and justified finite cumulative runtime budget.',
    'Rerun pure tests and review the final bound source/plan/resource contract before root schedules real work.',
    'After any actual checked_parts4 run, independently audit its complete command/input/object/receipt chain and exact kernel-state/export ledger.'],
 'actual_checked_parts56_evidence_read': False, 'proof_or_native_process_run': False,
 'shared_proof_lock_used': False, 'proof_acceptance': False, 'full_port_complete': False,
}
out = CLOUD / 'hol-checked-parts4-independent-source-review-v1.json'
with out.open('x') as stream:
    json.dump(report, stream, indent=2, sort_keys=True)
    stream.write('\n')
print(json.dumps({'report': str(out.relative_to(ROOT)), 'sha256': sha(out), 'tests_passed': result.testsRun,
                  'status': report['status']}))
