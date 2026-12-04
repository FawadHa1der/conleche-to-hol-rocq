"""Independent pure con-agua checks; no actual audit, build, tool scan or lock."""
import copy
import importlib.util
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
SOURCE = Path(__file__).resolve().parents[2] / 'review_native_conagua.py'
spec = importlib.util.spec_from_file_location('independent_native_conagua', SOURCE)
review = importlib.util.module_from_spec(spec)
spec.loader.exec_module(review)
GIB = 1024 ** 3

class IndependentConaguaTests(unittest.TestCase):
    def setUp(self):
        for target in ('subprocess.Popen', 'fcntl.flock'):
            guard = patch(target, side_effect=AssertionError('process/lock forbidden'))
            guard.start()
            self.addCleanup(guard.stop)

    def test_conagua_policy_does_not_mutate_conleche(self):
        self.assertEqual(review.common.POLICY['rss_cap_bytes'], 12 * GIB)
        self.assertEqual(review.common.POLICY['timeout_seconds'], 28800)
        self.assertEqual(review.POLICY['rss_cap_bytes'], 16 * GIB)
        self.assertEqual(review.POLICY['timeout_seconds'], 43200)
        review.check_policy(copy.deepcopy(review.POLICY))
        with self.assertRaises(ValueError):
            review.check_policy(copy.deepcopy(review.common.POLICY))

    def test_phase_must_be_conagua(self):
        phase = {'schema': 1, 'phase': 'conagua', 'status': 'default_build_passed_not_port_accepted',
            'worker_sha256': review.WORKER_SHA, 'proof_acceptance': False,
            'full_port_complete': False, 'warning_review_required': False}
        review.completed_phase_gate(phase)
        phase['phase'] = 'conleche'
        with self.assertRaises(ValueError):
            review.completed_phase_gate(phase)

    def test_exact_script_wrapper_command(self):
        actual = review.command_argv('/fake/pinned-python', Path('/fake/project'), 'freshness', review.TARGETS)
        self.assertEqual(actual[:4], ['/fake/pinned-python', '-I', '-B', '/fake/project/scripts/lake'])
        self.assertEqual(actual[4:8], ['--no-cache', '--no-build', '--rehash', 'build'])
        with self.assertRaises(ValueError):
            review.command_argv('/fake/pinned-python', Path('/fake/project'), 'build', review.TARGETS[:-1])

    def test_target_counts_do_not_accept_duplicates(self):
        modules = sorted('ConAgua.Fixture'+str(n) for n in range(1721))
        required = ['lib/lean/'+name.replace('.', '/')+suffix for name in modules
            for suffix in ('.olean', '.ilean', '.trace')]
        required += ['ir/'+name.replace('.', '/')+'.c' for name in modules]
        expected = {'modules': modules, 'required_files': sorted(required)}
        review.target_contract_gate(expected, review.TARGETS)
        expected['modules'][-1] = expected['modules'][0]
        with self.assertRaises(ValueError):
            review.target_contract_gate(expected, review.TARGETS)

    def manifests(self):
        profile = {'origin': 'https://example.invalid/Kraken', 'commit': 'a' * 40}
        project = {'version': '1.3.0', 'packagesDir': '.lake/packages', 'packages': [{
            'url': profile['origin'], 'type': 'git', 'subDir': None, 'scope': '', 'rev': profile['commit'],
            'name': 'Kraken', 'manifestFile': 'lake-manifest.json', 'inputRev': profile['commit'],
            'inherited': False, 'configFile': 'lakefile.toml'}], 'name': 'ConAgua', 'lakeDir': '.lake',
            'fixedToolchain': False}
        kraken = {'version': '1.1.0', 'packagesDir': '.lake/packages', 'packages': [], 'name': 'Kraken', 'lakeDir': '.lake'}
        return project, kraken, profile

    def test_kraken_identity_and_transitive_manifest_are_exact(self):
        project, kraken, profile = self.manifests()
        review.package_manifest_gate(project, kraken, profile)
        for key, value in [('rev', 'b' * 40), ('url', 'https://wrong.invalid/Kraken'), ('inherited', 0)]:
            changed = copy.deepcopy(project)
            changed['packages'][0][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                review.package_manifest_gate(changed, kraken, profile)
        kraken['packages'] = [{'name': 'Unexpected'}]
        with self.assertRaises(ValueError):
            review.package_manifest_gate(project, kraken, profile)

    def memory(self, available=24 * GIB):
        return {'host_total_bytes': 40 * GIB, 'host_available_bytes': available,
            'effective_headroom_bytes': min(available, 24 * GIB),
            'cgroups': [{'path': '/sys/fs/cgroup', 'usage_bytes': 8 * GIB,
                'limits_bytes': {'memory.max': 32 * GIB, 'memory.high': None},
                'events': {'oom': 0, 'oom_kill': 0, 'oom_group_kill': 0}}]}

    def resources(self):
        admission, final = self.memory(), self.memory()
        samples = [{'memory': self.memory(), 'elapsed_seconds': 35000,
            'members': [{'pid': 10, 'ppid': 9, 'pgrp': 10, 'start_ticks': 1, 'rss_bytes': 15 * GIB}]}]
        receipt = {'sampled_peak_group_rss_bytes': 15 * GIB, 'minimum_headroom_bytes': 24 * GIB,
            'elapsed_seconds': 40000, 'leader': {'pid': 10, 'ppid': 9, 'pgrp': 10, 'start_ticks': 1}}
        return receipt, admission, final, samples

    def test_valid_twelve_hour_profile_is_not_capped_at_eight_hours(self):
        review.resource_history_gate(*self.resources())

    def test_admission_needs_twenty_three_gib(self):
        receipt, admission, final, samples = self.resources()
        admission = self.memory(22 * GIB)
        receipt['minimum_headroom_bytes'] = 22 * GIB
        with self.assertRaises(ValueError):
            review.resource_history_gate(receipt, admission, final, samples)

    def test_live_rss_cap_is_sixteen_gib(self):
        receipt, admission, final, samples = self.resources()
        samples[0]['members'][0]['rss_bytes'] = 17 * GIB
        receipt['sampled_peak_group_rss_bytes'] = 17 * GIB
        with self.assertRaises(ValueError):
            review.resource_history_gate(receipt, admission, final, samples)

    def test_live_reserve_remains_seven_gib(self):
        receipt, admission, final, samples = self.resources()
        samples[0]['memory'] = self.memory(6 * GIB)
        receipt['minimum_headroom_bytes'] = 6 * GIB
        with self.assertRaises(ValueError):
            review.resource_history_gate(receipt, admission, final, samples)

    def test_twelve_hour_limit_is_enforced(self):
        receipt, admission, final, samples = self.resources()
        receipt['elapsed_seconds'] = 43201
        with self.assertRaises(ValueError):
            review.resource_history_gate(receipt, admission, final, samples)

    def test_cache_only_allows_log_store_and_exact_owners(self):
        artifacts = {'files': {'project': {}, 'Kraken': {}, 'warning_log_store': {}}}
        review.cache_layout_gate(artifacts, ['logs'], False)
        for names, stage in [(['logs', 'outputs'], False), (['artifacts'], False), (['logs'], True)]:
            with self.subTest(names=names, stage=stage), self.assertRaises(ValueError):
                review.cache_layout_gate(artifacts, names, stage)
        artifacts['files']['Foreign'] = {}
        with self.assertRaises(ValueError):
            review.cache_layout_gate(artifacts, [], False)

    def warning_records(self):
        warning = {'level': 'warning', 'message': 'unused variable'}
        trace = {'depHash': 'a' * 16, 'synthetic': False,
            'log': [{'level': 'trace', 'message': 'compiler command'}, warning]}
        return 'logs/ConAgua/' + 'a' * 16 + '.json', {'module': 'ConAgua/Fixture.lean', 'log': [warning]}, trace

    def test_warning_store_must_match_actual_fresh_trace(self):
        relative, record, trace = self.warning_records()
        self.assertEqual(len(review.warning_store_gate(relative, record, trace)), 1)
        changed = copy.deepcopy(record)
        changed['log'][0]['message'] = 'different log'
        with self.assertRaises(ValueError):
            review.warning_store_gate(relative, changed, trace)
        trace['synthetic'] = True
        with self.assertRaises(ValueError):
            review.warning_store_gate(relative, record, trace)

    def test_warning_store_classification_cannot_be_forged(self):
        relative, record, trace = self.warning_records()
        record['log'][0].update(level='error', classification='warning_requires_human_scope_review')
        result = review.warning_store_gate(relative, record, trace)
        self.assertEqual(result[0]['classification'], 'error_requires_failure')

    def test_json_duplicate_and_nonfinite_rejected(self):
        for value in ('{"a":1,"a":2}', '{"a":NaN}', '{"a":1e309}'):
            with self.subTest(value=value), self.assertRaises(ValueError):
                review.strict_json(value)

if __name__ == '__main__':
    unittest.main(verbosity=2)
