#!/usr/bin/env python3
"""Pure fail-closed boundary/resource checks; no proof or compiler execution."""
import copy
import fcntl
import json
import subprocess
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import review_hol_static32 as review


class Static32ReviewTests(unittest.TestCase):
    def setUp(self):
        for target, name in ((subprocess, 'Popen'), (fcntl, 'flock'), (review.linux_job, 'run')):
            guard = patch.object(target, name, side_effect=AssertionError('proof process or lock forbidden'))
            guard.start()
            self.addCleanup(guard.stop)
        self.paths = [Path('/fixture') / value for value in ('core', 'prefix', 'foundation', 'checker', 'base32', 'base64', 'relational11', 'table21', 'checked_parts56', 'checked_parts4')]
        self.scopes = {'Fixture': ['Hol_loader', 'Hol_fast']}
        self.result = {
            'status': 'fresh_static32_exact137_exports_and_state_extension_passed',
            'baseline_project_units_replayed_if_passed': 242,
            'fresh_mathematical_compiler_opens': self.scopes,
            'core_build': str(self.paths[0]), 'prefix': str(self.paths[1]), 'foundation_build': str(self.paths[2]),
            'checker5_build': str(self.paths[3]), 'base32_build': str(self.paths[4]), 'base64_build': str(self.paths[5]), 'relational11_build': str(self.paths[6]), 'table21_build': str(self.paths[7]), 'checked_parts56_build': str(self.paths[8]), 'checked_parts4_build': str(self.paths[9]),
            'checked_parts4_result_sha256': review.static.CHECKED_PARTS4_RESULT_SHA,
            'checked_parts4_ledger_sha256': review.static.CHECKED_PARTS4_LEDGER_SHA,
            'checked_parts4_actual_review_sha256': review.static.PREDECESSOR_ACTUAL_REVIEW_SHA,
            'checked_parts4_runtime_receipt_sha256': review.static.PREDECESSOR_RUNTIME_RECEIPT_SHA,
            'expected_export_ledger_sha256': review.static.LEDGER_SHA,
            'scope': '32 selected static mathematical units after exact prefix210; not registry446 or stage2',
            'full_port_complete': False, 'port_proof_acceptance': False, 'historical_registry_identity_claimed': False,
            'historical_mathematical_compile_argv_recovered': False, 'historical_ordered_compiler_opens_recovered': False}
        self.receipt = {'policy': {'timeout_seconds': 840, 'rss_cap_bytes': 1024 ** 3,
                        'reserve_bytes': 7 * 1024 ** 3, 'sampling_seconds': 0.1},
                        'sampled_peak_group_rss_bytes': 240 * 1024 ** 2, 'minimum_headroom_bytes': 12 * 1024 ** 3}

    def test_exact_boundaries_and_policy_pass(self):
        review.check_boundary(self.result, *self.paths, self.scopes)
        review.check_policy(self.receipt, 840)

    def test_missing_actual_result_refused_after_driver_identity_checks(self):
        with tempfile.TemporaryDirectory() as directory:
            paths = [Path(directory)] * 11
            with patch.object(review.linux_job, 'sha', side_effect=[review.DRIVER_SHA, review.PREDECESSOR_REVIEW_SHA, review.PLAN_SHA]) as hashes, \
                 patch.object(review.linux_job, 'run', side_effect=AssertionError('proof execution forbidden')) as run:
                with self.assertRaises(FileNotFoundError):
                    review.verify_static32_result(*paths)
                self.assertEqual(hashes.call_count, 3)
                run.assert_not_called()

    def test_every_boundary_field_required(self):
        for key in self.result:
            with self.subTest(key=key):
                result = copy.deepcopy(self.result)
                del result[key]
                with self.assertRaises(ValueError):
                    review.check_boundary(result, *self.paths, self.scopes)

    def test_false_flags_are_literal_and_exceptions_rejected(self):
        for key in ('full_port_complete', 'port_proof_acceptance', 'historical_registry_identity_claimed',
                    'historical_mathematical_compile_argv_recovered', 'historical_ordered_compiler_opens_recovered'):
            for value in (True, 0, None, 'false'):
                with self.subTest(key=key, value=value):
                    result = {**self.result, key: value}
                    with self.assertRaises(ValueError):
                        review.check_boundary(result, *self.paths, self.scopes)
        with self.assertRaises(ValueError):
            review.check_boundary({**self.result, 'exception': 'past failure'}, *self.paths, self.scopes)

    def test_forged_status_paths_identity_and_namespace_rejected(self):
        for key, value in (('status', 'command_passed_not_proof_accepted'), ('base64_build', '/other'),
                           ('checked_parts4_result_sha256', '0' * 64), ('checked_parts4_ledger_sha256', '0' * 64),
                           ('checked_parts4_actual_review_sha256', '0' * 64),
                           ('checked_parts4_runtime_receipt_sha256', '0' * 64),
                           ('baseline_project_units_replayed_if_passed', 446),
                           ('fresh_mathematical_compiler_opens', {'Fixture': ['Hol_fast', 'Hol_loader']})):
            with self.assertRaises(ValueError):
                review.check_boundary({**self.result, key: value}, *self.paths, self.scopes)

    def test_resource_policy_weakening_or_mismatch_rejected(self):
        for key, value in (('timeout_seconds', 841), ('rss_cap_bytes', 2 * 1024 ** 3),
                           ('reserve_bytes', 6 * 1024 ** 3), ('sampling_seconds', 1.0)):
            receipt = copy.deepcopy(self.receipt)
            receipt['policy'][key] = value
            with self.assertRaises(ValueError):
                review.check_policy(receipt, 840)
        for key, value in (('sampled_peak_group_rss_bytes', 1024 ** 3 + 1),
                           ('minimum_headroom_bytes', 7 * 1024 ** 3 - 1)):
            with self.assertRaises(ValueError):
                review.check_policy({**self.receipt, key: value}, 840)


class IsolatedEvidenceTests(unittest.TestCase):
    """Only temporary synthetic artifacts; executables are text and never run."""
    def setUp(self):
        for target, name in ((subprocess, 'Popen'), (fcntl, 'flock'), (review.linux_job, 'run')):
            guard = patch.object(target, name, side_effect=AssertionError('proof process or lock forbidden'))
            guard.start()
            self.addCleanup(guard.stop)
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.attempt = self.root / 'attempt'
        self.attempt.mkdir()
        self.exe = self.root / 'nonexecutable-fixture'
        self.source = self.root / 'source.ml'
        self.output = self.root / 'object.cmo'
        for path in (self.exe, self.source, self.output):
            path.write_text('synthetic fixture; never executed: ' + path.name)
        gib = 1024 ** 3
        self.memory = {
            'utc': '2026-12-04T00:00:00+00:00', 'host_total_bytes': 64*gib,
            'host_available_bytes': 40*gib, 'effective_headroom_bytes': 24*gib,
            'scope': 'visible cgroup v2 ancestors; host ancestors outside namespace are unobservable',
            'cgroups': [{'path': '/sys/fs/cgroup/fixture', 'usage_bytes': 8*gib,
                        'limits_bytes': {'memory.max': 32*gib, 'memory.high': None},
                        'events': {'oom': 0, 'oom_kill': 0, 'high': 0, 'max': 0}}]}
        self.member = {'pid': 123, 'pgrp': 123, 'ppid': 1, 'start_ticks': 456,
                       'rss_bytes': 240*1024**2, 'state': 'R'}
        self.samples = [{'memory': copy.deepcopy(self.memory), 'members': [copy.deepcopy(self.member)],
                         'elapsed_seconds': 0.5}]
        self.final = copy.deepcopy(self.memory)
        self.receipt = {
            'command': [str(self.exe), '-c', str(self.source)], 'cwd': str(self.root),
            'executable': {'path': str(self.exe), 'sha256': review.linux_job.sha(self.exe)},
            'inputs': {str(self.source): review.linux_job.sha(self.source)},
            'expected_outputs': [str(self.output)], 'outputs': {str(self.output): review.linux_job.sha(self.output)},
            'runner_sha256': review.linux_job.sha(review.linux_job.__file__),
            'policy': {'timeout_seconds': 90, 'rss_cap_bytes': gib, 'reserve_bytes': 7*gib, 'sampling_seconds': 0.1},
            'status': 'command_passed_not_proof_accepted', 'exit_code': 0, 'failure': None,
            'full_port_complete': False, 'proof_acceptance': False, 'scope': 'command execution evidence only',
            'leader': copy.deepcopy(self.member), 'elapsed_seconds': 1.5,
            'sampled_peak_group_rss_bytes': self.member['rss_bytes'], 'minimum_headroom_bytes': 24*gib}
        self.expected = {'label': 'Fixture', 'command': self.receipt['command'][:],
                         'outputs': [str(self.output)], 'seconds': 90}
        self.growing = dict(self.receipt['inputs'])
        self.save()

    def save(self):
        """Refresh every digest so semantic failures cannot rely on stale hashes."""
        for name, data in (('request.json', {k: self.receipt[k] for k in
                ('command', 'cwd', 'executable', 'inputs', 'expected_outputs', 'runner_sha256', 'policy')}),
                ('admission.json', self.memory), ('final-memory.json', self.final)):
            (self.attempt / name).write_text(json.dumps(data))
        (self.attempt / 'samples.jsonl').write_text(''.join(json.dumps(s) + '\n' for s in self.samples))
        (self.attempt / 'command.log').write_text('synthetic command log, not HOL acceptance\n')
        names = ('request.json', 'admission.json', 'final-memory.json', 'samples.jsonl', 'command.log')
        self.receipt['evidence_files'] = {name: review.linux_job.sha(self.attempt / name) for name in names}
        (self.attempt / 'receipt.json').write_text(json.dumps(self.receipt))
        self.entry = review.hol_evidence.command_record('Fixture', self.attempt, self.receipt)

    def verify(self):
        return review.verify_step(self.entry, self.expected, self.root, self.growing, {})

    def reject_semantic_mutation(self):
        self.save()
        # Establish that all refreshed file, request, artifact and receipt hashes agree.
        review.hol_evidence.verify_command(self.entry, self.receipt['runner_sha256'])
        with self.assertRaises((ValueError, KeyError, TypeError)):
            self.verify()

    def test_complete_isolated_command_evidence(self):
        self.assertEqual(self.verify()['status'], 'command_passed_not_proof_accepted')

    def test_missing_receipt(self):
        (self.attempt / 'receipt.json').unlink()
        with self.assertRaises(FileNotFoundError):
            self.verify()

    def test_unpinned_changed_receipt(self):
        (self.attempt / 'receipt.json').write_text('{}')
        with self.assertRaisesRegex(ValueError, 'receipt hash'):
            self.verify()

    def test_changed_artifact(self):
        self.output.write_text('tampered')
        with self.assertRaisesRegex(ValueError, 'artifact hash'):
            self.verify()

    def test_changed_raw_log(self):
        (self.attempt / 'command.log').write_text('tampered')
        with self.assertRaisesRegex(ValueError, 'evidence hash'):
            self.verify()

    def test_rehashed_unrelated_command(self):
        self.receipt['command'] = [str(self.exe), 'unrelated']
        self.reject_semantic_mutation()

    def test_rehashed_missing_inherited_input(self):
        self.receipt['inputs'] = {}
        self.reject_semantic_mutation()

    def test_rehashed_wrong_policy(self):
        self.receipt['policy']['timeout_seconds'] = 91
        self.reject_semantic_mutation()

    def test_rehashed_forged_peak(self):
        self.receipt['sampled_peak_group_rss_bytes'] -= 1
        self.reject_semantic_mutation()

    def test_rehashed_forged_minimum(self):
        self.receipt['minimum_headroom_bytes'] += 1
        self.reject_semantic_mutation()

    def test_rehashed_false_headroom(self):
        self.samples[0]['memory']['effective_headroom_bytes'] += 1
        self.reject_semantic_mutation()

    def test_rehashed_insufficient_admission(self):
        self.memory['cgroups'][0]['usage_bytes'] = 25*1024**3
        self.memory['effective_headroom_bytes'] = 7*1024**3
        self.reject_semantic_mutation()

    def test_rehashed_live_reserve_failure(self):
        memory = self.samples[0]['memory']
        memory['cgroups'][0]['usage_bytes'] = 26*1024**3
        memory['effective_headroom_bytes'] = 6*1024**3
        self.reject_semantic_mutation()

    def test_rehashed_live_rss_failure(self):
        self.samples[0]['members'][0]['rss_bytes'] = 1024**3 + 1
        self.reject_semantic_mutation()

    def test_rehashed_duplicate_member(self):
        self.samples[0]['members'] *= 2
        self.reject_semantic_mutation()

    def test_rehashed_escaped_group(self):
        self.samples[0]['members'][0]['pgrp'] = 999
        self.reject_semantic_mutation()

    def test_rehashed_leader_identity_change(self):
        self.samples[0]['members'][0]['start_ticks'] += 1
        self.reject_semantic_mutation()

    def test_rehashed_sample_after_cap(self):
        self.samples[0]['elapsed_seconds'] = 91
        self.receipt['elapsed_seconds'] = 92
        self.reject_semantic_mutation()

    def test_rehashed_nonmonotonic_samples(self):
        self.samples *= 2
        self.samples[1] = copy.deepcopy(self.samples[1])
        self.samples[1]['elapsed_seconds'] = 0.4
        self.reject_semantic_mutation()

    def test_rehashed_nonfinite_sample(self):
        self.samples[0]['elapsed_seconds'] = float('nan')
        self.reject_semantic_mutation()

    def test_rehashed_boolean_resource_integer(self):
        self.samples[0]['members'][0]['rss_bytes'] = True
        self.reject_semantic_mutation()

    def test_rehashed_cgroup_ancestry_change(self):
        self.final['cgroups'][0]['path'] += '/changed'
        self.reject_semantic_mutation()

    def test_rehashed_oom_increment(self):
        self.final['cgroups'][0]['events']['oom_kill'] += 1
        self.reject_semantic_mutation()

    def test_rehashed_missing_oom_counter(self):
        del self.samples[0]['memory']['cgroups'][0]['events']['oom']
        self.reject_semantic_mutation()

    def test_rehashed_false_acceptance(self):
        self.receipt['proof_acceptance'] = True
        self.reject_semantic_mutation()

    def test_zero_live_samples_supported(self):
        self.samples = []
        self.receipt['sampled_peak_group_rss_bytes'] = 0
        self.save()
        self.verify()

    def test_final_hashing_time_and_memory_are_not_live_samples(self):
        self.receipt['elapsed_seconds'] = 120
        self.final['cgroups'][0]['usage_bytes'] = 26*1024**3
        self.final['effective_headroom_bytes'] = 6*1024**3
        self.save()
        self.verify()


if __name__ == '__main__':
    unittest.main()


