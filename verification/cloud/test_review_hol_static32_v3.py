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
import review_hol_static32_v3 as review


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


class TerminalRecheckTests(unittest.TestCase):
    """Persistent late changes must fail even with the shared hash cache."""
    setUp = IsolatedEvidenceTests.setUp
    save = IsolatedEvidenceTests.save
    def test_terminal_recheck_closes_cached_source_object_executable_changes(self):
        for field in ('source', 'output', 'exe'):
            with self.subTest(field=field):
                path = getattr(self, field)
                original = path.read_bytes()
                cache = {}
                snapshot = review.TerminalSnapshot()
                snapshot.watch_tree(self.root)
                review.verify_step(self.entry, self.expected, self.root, self.growing, cache)
                path.write_text('late changed ' + field)
                # Reproduce the old cache behavior, then require the new final guard.
                review.verify_step(self.entry, self.expected, self.root, self.growing, cache)
                with self.assertRaisesRegex(ValueError, 'terminal evidence content'):
                    snapshot.finish(cache)
                path.write_bytes(original)

    def test_terminal_recheck_also_rejects_cache_only_file_mutation(self):
        cache = {}
        review.verify_step(self.entry, self.expected, self.root, self.growing, cache)
        self.source.write_text('changed before newly collecting cache pins')
        with self.assertRaisesRegex(ValueError, 'digest conflict'):
            review.TerminalSnapshot().finish(cache)

    def test_terminal_recheck_controls_and_raw_evidence(self):
        controls = [self.attempt / name for name in
                    ('request.json', 'receipt.json', 'command.log', 'samples.jsonl', 'admission.json', 'final-memory.json')]
        for name in ('result.json', 'ledger.json', 'inputs.json', 'helper.py', 'source-provenance.json'):
            path = self.root / name
            path.write_text('original fixture ' + name)
            controls.append(path)
        for path in controls:
            with self.subTest(name=path.name):
                before = path.read_bytes()
                snapshot = review.TerminalSnapshot()
                snapshot.watch_tree(self.root)
                path.write_text('late control mutation')
                with self.assertRaisesRegex(ValueError, 'terminal evidence content'):
                    snapshot.finish({})
                path.write_bytes(before)

    def test_terminal_recheck_new_inventory_member(self):
        snapshot = review.TerminalSnapshot()
        snapshot.watch_tree(self.root)
        (self.root / 'unexpected.cmo').write_text('late added object')
        with self.assertRaisesRegex(ValueError, 'directory inventory'):
            snapshot.finish({})

    def test_terminal_recheck_removed_artifact(self):
        snapshot = review.TerminalSnapshot()
        snapshot.watch_tree(self.root)
        self.output.unlink()
        with self.assertRaises(FileNotFoundError):
            snapshot.finish({})

    def test_terminal_recheck_external_provenance_alias(self):
        first, second = self.root / 'first', self.root / 'second'
        first.write_text('identical bytes')
        second.write_text('identical bytes')
        alias = self.root / 'provenance-alias'
        alias.symlink_to(first)
        snapshot = review.TerminalSnapshot()
        snapshot.watch_file(alias)
        alias.unlink()
        alias.symlink_to(second)
        with self.assertRaisesRegex(ValueError, 'path identity'):
            snapshot.finish({})

    def test_terminal_recheck_supplied_root_alias(self):
        first, second = self.root / 'dir-first', self.root / 'dir-second'
        first.mkdir()
        second.mkdir()
        for directory in (first, second):
            (directory / 'same').write_text('identical bytes')
        alias = self.root / 'build-alias'
        alias.symlink_to(first, target_is_directory=True)
        snapshot = review.TerminalSnapshot()
        snapshot.watch_alias(alias)
        snapshot.watch_file(alias / 'same')
        alias.unlink()
        alias.symlink_to(second, target_is_directory=True)
        with self.assertRaisesRegex(ValueError, 'path identity'):
            snapshot.finish({})

    def test_terminal_recheck_ancestor_alias(self):
        first, second = self.root / 'ancestor-first', self.root / 'ancestor-second'
        first.mkdir()
        second.mkdir()
        alias = self.root / 'ancestor-alias'
        alias.symlink_to(first, target_is_directory=True)
        # Both descendants lead to the same canonical file, so only checking
        # the leaf resolution would miss this ancestor's persistent change.
        (first / 'source').symlink_to(self.source)
        (second / 'source').symlink_to(self.source)
        snapshot = review.TerminalSnapshot()
        snapshot.watch_file(alias / 'source')
        alias.unlink()
        alias.symlink_to(second, target_is_directory=True)
        with self.assertRaisesRegex(ValueError, 'path identity'):
            snapshot.finish({})

    def test_terminal_snapshot_rejects_conflicting_original_digest(self):
        snapshot = review.TerminalSnapshot()
        with self.assertRaisesRegex(ValueError, 'digest conflict'):
            snapshot.watch_file(self.source, '0' * 64)

    def test_terminal_snapshot_captures_nested_contract_paths(self):
        snapshot = review.TerminalSnapshot()
        review.watch_contract_paths(snapshot, ({'source': self.source}, [self.output, (self.exe,)]))
        self.assertEqual(set(snapshot.files), {str(self.source), str(self.output), str(self.exe)})
        snapshot.finish({})

    def test_terminal_snapshot_read_json_matches_pinned_bytes(self):
        snapshot = review.TerminalSnapshot()
        path = self.attempt / 'receipt.json'
        self.assertEqual(snapshot.read_json(path, self.entry['receipt_sha256']), self.receipt)
        path.write_text('{}')
        with self.assertRaisesRegex(ValueError, 'JSON changed'):
            snapshot.read_json(path)

    def test_terminal_snapshot_is_finite_not_atomic(self):
        snapshot = review.TerminalSnapshot()
        snapshot.watch_tree(self.root)
        before = self.source.read_bytes()
        self.source.write_text('unobserved write')
        self.source.write_bytes(before)
        # This is the stated limit of before/after checks, not a proof claim.
        snapshot.finish({})

    def test_snapshot_collection_covers_external_inputs_helpers_and_raw_controls(self):
        build, prefix = self.root / 'build', self.root / 'prefix'
        build.mkdir()
        (prefix / 'bin').mkdir(parents=True)
        (prefix / 'lib').mkdir()
        library = prefix / 'lib' / 'fixture.cma'
        library.write_text('fixture library')
        ledger = build / 'static32-ledger.json'
        ledger.write_text('{}')
        result = {'inputs': self.growing, 'commands': [self.entry], 'ledger_sha256': review.linux_job.sha(ledger)}
        (build / 'static32-result.json').write_text(json.dumps(result))
        (build / 'inputs.json').write_text('{}')
        snapshot = review.TerminalSnapshot()
        review.snapshot_evidence(snapshot, [(build, 'static32')], prefix)
        required = [self.source, self.output, self.exe, library, ledger, build / 'inputs.json',
                    build / 'static32-result.json', Path(review.__file__), Path(review.hol_evidence.__file__)]
        required += list(self.attempt.iterdir())
        self.assertTrue({str(path) for path in required} <= set(snapshot.files))
        snapshot.finish({})
        for path in (self.source, library, ledger, build / 'static32-result.json', self.attempt / 'request.json'):
            with self.subTest(path=path.name):
                before = path.read_bytes()
                path.write_text('persistent late mutation')
                with self.assertRaisesRegex(ValueError, 'terminal evidence content'):
                    snapshot.finish({})
                path.write_bytes(before)

    def directory_alias_fixture(self):
        tree, target = self.root / 'tree', self.root / 'external-package'
        tree.mkdir()
        target.mkdir()
        (target / 'original.cma').write_text('original library bytes')
        (tree / 'package').symlink_to(target, target_is_directory=True)
        return tree, target

    def test_nested_directory_alias_is_rejected_before_descendant_mutation(self):
        tree, target = self.directory_alias_fixture()
        snapshot = review.TerminalSnapshot()
        with self.assertRaisesRegex(ValueError, 'nested directory symlink'):
            snapshot.watch_tree(tree)
        (target / 'original.cma').write_text('changed library bytes')
        with self.assertRaisesRegex(ValueError, 'nested directory symlink'):
            snapshot.watch_tree(tree)

    def test_stable_directory_alias_rejects_added_descendant(self):
        tree, target = self.directory_alias_fixture()
        snapshot = review.TerminalSnapshot()
        (target / 'added.cmi').write_text('unlisted interface')
        with self.assertRaisesRegex(ValueError, 'nested directory symlink'):
            snapshot.watch_tree(tree)

    def test_new_nested_directory_alias_is_rejected_at_terminal_check(self):
        tree, target = self.root / 'initial-tree', self.root / 'late-package'
        tree.mkdir()
        target.mkdir()
        snapshot = review.TerminalSnapshot()
        snapshot.watch_tree(tree)
        (target / 'added.cmi').write_text('late interface')
        (tree / 'package').symlink_to(target, target_is_directory=True)
        with self.assertRaisesRegex(ValueError, 'nested directory symlink'):
            snapshot.finish({})

    def test_cycle_directory_alias_rejected_without_recursion(self):
        tree = self.root / 'cyclic-tree'
        tree.mkdir()
        (tree / 'cycle').symlink_to(tree, target_is_directory=True)
        with self.assertRaisesRegex(ValueError, 'nested directory symlink'):
            review.TerminalSnapshot().watch_tree(tree)

    def test_supplied_root_directory_alias_and_nested_file_alias_remain_supported(self):
        target = self.root / 'root-target'
        target.mkdir()
        (target / 'source-alias').symlink_to(self.source)
        root_alias = self.root / 'supplied-root-alias'
        root_alias.symlink_to(target, target_is_directory=True)
        snapshot = review.TerminalSnapshot()
        snapshot.watch_tree(root_alias)
        self.assertIn(str(root_alias / 'source-alias'), snapshot.files)
        snapshot.finish({})
        self.source.write_text('changed file-symlink target bytes')
        with self.assertRaisesRegex(ValueError, 'terminal evidence content'):
            snapshot.finish({})

    def test_snapshot_collector_rejects_toolchain_directory_alias_before_controls(self):
        prefix, target = self.root / 'linked-prefix', self.root / 'linked-package'
        (prefix / 'bin').mkdir(parents=True)
        (prefix / 'lib').mkdir()
        target.mkdir()
        original = target / 'original.cma'
        original.write_text('declared library fixture')
        (prefix / 'lib' / 'package').symlink_to(target, target_is_directory=True)
        snapshot = review.TerminalSnapshot()
        snapshot.watch_file(original, review.linux_job.sha(original))
        (target / 'added.cmi').write_text('unlisted interface fixture')
        with self.assertRaisesRegex(ValueError, 'nested directory symlink'):
            review.snapshot_evidence(snapshot, [], prefix)


if __name__ == '__main__':
    unittest.main()


