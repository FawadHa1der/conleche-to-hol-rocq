#!/usr/bin/env python3
"""Pure recorded-resource arithmetic regressions; no live memory/process reads."""
import sys
sys.dont_write_bytecode = True

import copy
import json
from pathlib import Path
import tempfile
import unittest

import rocq_failed_main_prefix_common_v4 as common
from failed_main_prefix_test_support_v4 import fake_only, readonly


def memory(headroom, *, path='/SYNTHETIC_CGROUP', usage=0, limit=None):
    return {'host_total_bytes': 64 * common.GIB,
            'host_available_bytes': headroom,
            'effective_headroom_bytes': min(headroom, max(0, limit - usage)) if limit is not None else headroom,
            'cgroups': [{'path': path, 'usage_bytes': usage,
                         'limits_bytes': {'memory.max': limit, 'memory.high': None},
                         'events': {'oom': 0, 'oom_kill': 0}}]}


class RecordedResourceTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='synthetic-failed-prefix-resources-')
        self.addCleanup(self.tmp.cleanup)
        self.attempt = Path(self.tmp.name)
        self.blockers = fake_only()
        self.blockers.__enter__()
        self.addCleanup(self.blockers.__exit__, None, None, None)
        self.limits = common.policy(120, common.GIB)
        self.admission = memory(32 * common.GIB)
        self.final = copy.deepcopy(self.admission)
        self.leader = {'pid': 9123, 'pgrp': 9123, 'start_ticks': 41}
        self.samples = [{'elapsed_seconds': 0.1, 'memory': memory(16 * common.GIB),
                         'members': [{'pid': 9123, 'pgrp': 9123, 'start_ticks': 41, 'rss_bytes': common.GIB // 4},
                                     {'pid': 9124, 'pgrp': 9123, 'start_ticks': 42, 'rss_bytes': common.GIB // 4}]}]
        self.receipt = {'leader': copy.deepcopy(self.leader), 'minimum_headroom_bytes': 16 * common.GIB,
                        'sampled_peak_group_rss_bytes': common.GIB // 2, 'elapsed_seconds': 0.2}

    def check(self):
        for name, value in [('admission.json', self.admission), ('final-memory.json', self.final)]:
            (self.attempt / name).write_text(json.dumps(value) + '\n')
        (self.attempt / 'samples.jsonl').write_text(''.join(json.dumps(row) + '\n' for row in self.samples))
        with readonly():
            common.verify_new_resources(common.Audit(), self.receipt, self.attempt, self.limits)

    def test_valid_recorded_admission_group_sum_and_counters(self):
        self.check()

    def test_host_and_all_visible_max_high_limits_determine_headroom(self):
        value = memory(1000, usage=100, limit=900)
        value['cgroups'][0]['limits_bytes']['memory.high'] = 700
        value['cgroups'].append({'path': '/SYNTHETIC_PARENT', 'usage_bytes': 50,
                                 'limits_bytes': {'memory.max': 550, 'memory.high': None},
                                 'events': {'oom': 0, 'oom_kill': 0}})
        value['effective_headroom_bytes'] = 500
        self.assertEqual(common.memory_headroom(value), 500)
        value['host_available_bytes'] = 400
        value['effective_headroom_bytes'] = 400
        self.assertEqual(common.memory_headroom(value), 400)

    def test_usage_exceeding_finite_limit_saturates_to_zero(self):
        self.assertEqual(common.memory_headroom(memory(1000, usage=300, limit=200)), 0)

    def test_forged_effective_headroom_is_rejected(self):
        value = memory(1000, usage=900, limit=1000)
        value['effective_headroom_bytes'] = 1000
        with self.assertRaisesRegex(RuntimeError, 'headroom arithmetic'):
            common.memory_headroom(value)

    def test_cgroup_paths_and_memory_primitive_types_are_strict(self):
        for mutate in (
            lambda row: row.update(host_available_bytes=True),
            lambda row: row['cgroups'][0].update(usage_bytes=-1),
            lambda row: row['cgroups'][0]['limits_bytes'].update({'memory.high': 1.0}),
            lambda row: row['cgroups'][0]['events'].update(oom=False),
            lambda row: row.update(cgroups=[]),
            lambda row: row['cgroups'].append(copy.deepcopy(row['cgroups'][0])),
            lambda row: row['cgroups'][0].update(path='relative'),
        ):
            value = memory(1000)
            mutate(value)
            with self.subTest(value=value), self.assertRaises(RuntimeError):
                common.memory_headroom(value)

    def test_exact_admission_and_live_bounds_are_allowed(self):
        self.admission = memory(self.limits['rss_cap_bytes'] + self.limits['reserve_bytes'])
        self.samples[0]['memory'] = memory(self.limits['reserve_bytes'])
        self.samples[0]['members'] = [{**self.leader, 'rss_bytes': self.limits['rss_cap_bytes']}]
        self.receipt.update(minimum_headroom_bytes=self.limits['reserve_bytes'],
                            sampled_peak_group_rss_bytes=self.limits['rss_cap_bytes'])
        self.check()

    def test_admission_one_byte_below_cap_plus_reserve_is_rejected(self):
        self.admission = memory(self.limits['rss_cap_bytes'] + self.limits['reserve_bytes'] - 1)
        with self.assertRaisesRegex(RuntimeError, 'admission below cap plus reserve'):
            self.check()

    def test_group_rss_is_sum_of_members_not_largest_member(self):
        for member in self.samples[0]['members']:
            member['rss_bytes'] = self.limits['rss_cap_bytes'] * 3 // 4
        self.receipt['sampled_peak_group_rss_bytes'] = sum(row['rss_bytes'] for row in self.samples[0]['members'])
        with self.assertRaisesRegex(RuntimeError, 'RSS/reserve violates policy'):
            self.check()

    def test_sampled_live_reserve_one_byte_under_is_rejected(self):
        self.samples[0]['memory'] = memory(self.limits['reserve_bytes'] - 1)
        self.receipt['minimum_headroom_bytes'] = self.limits['reserve_bytes'] - 1
        with self.assertRaisesRegex(RuntimeError, 'RSS/reserve violates policy'):
            self.check()

    def test_recomputed_peak_and_minimum_must_match_receipt(self):
        for field in ('sampled_peak_group_rss_bytes', 'minimum_headroom_bytes'):
            saved = self.receipt[field]
            self.receipt[field] += 1
            with self.subTest(field=field), self.assertRaisesRegex(RuntimeError, 'aggregate sample measurements differ'):
                self.check()
            self.receipt[field] = saved

    def test_zero_sample_fast_exit_uses_initial_minimum_and_zero_peak(self):
        self.samples = []
        self.receipt.update(minimum_headroom_bytes=self.admission['effective_headroom_bytes'],
                            sampled_peak_group_rss_bytes=0, elapsed_seconds=0.0)
        self.check()

    def test_final_memory_is_validated_without_inventing_a_live_sample(self):
        # Frozen runner aggregates initial and loop samples, not final-memory.
        self.final = memory(1)
        self.check()

    def test_final_oom_and_oom_kill_increments_are_rejected(self):
        for counter in ('oom', 'oom_kill'):
            self.final = copy.deepcopy(self.admission)
            self.final['cgroups'][0]['events'][counter] = 1
            with self.subTest(counter=counter), self.assertRaisesRegex(RuntimeError, 'OOM increment'):
                self.check()

    def test_unchanged_nonzero_oom_counters_are_not_new_events(self):
        for memory_row in (self.admission, self.final, self.samples[0]['memory']):
            memory_row['cgroups'][0]['events'].update(oom=4, oom_kill=2)
        self.check()

    def test_changed_final_cgroup_ancestry_is_rejected(self):
        self.final['cgroups'][0]['path'] = '/DIFFERENT_SYNTHETIC_CGROUP'
        with self.assertRaisesRegex(RuntimeError, 'cgroup ancestry changed'):
            self.check()

    def test_wrong_leader_group_and_reused_leader_identity_are_rejected(self):
        self.receipt['leader']['pgrp'] = 9124
        with self.assertRaisesRegex(RuntimeError, 'process-group leader'):
            self.check()
        self.receipt['leader'] = copy.deepcopy(self.leader)
        self.samples[0]['members'][0]['start_ticks'] = 400
        with self.assertRaisesRegex(RuntimeError, 'leader identity changed'):
            self.check()

    def test_foreign_group_or_duplicate_member_is_rejected(self):
        self.samples[0]['members'][1]['pgrp'] = 8000
        with self.assertRaisesRegex(RuntimeError, 'escaped or duplicates owned group'):
            self.check()
        self.samples[0]['members'][1] = copy.deepcopy(self.samples[0]['members'][0])
        with self.assertRaisesRegex(RuntimeError, 'escaped or duplicates owned group'):
            self.check()

    def test_leader_pgrp_must_be_primitive_integer(self):
        self.receipt['leader'] = {'pid': 1, 'pgrp': True, 'start_ticks': 41}
        self.samples[0]['members'] = [{'pid': 1, 'pgrp': 1, 'start_ticks': 41, 'rss_bytes': common.GIB // 2}]
        with self.assertRaises(RuntimeError):
            self.check()

    def test_member_pgrp_must_be_primitive_integer(self):
        self.receipt['leader'] = {'pid': 1, 'pgrp': 1, 'start_ticks': 41}
        self.samples[0]['members'] = [{'pid': 1, 'pgrp': True, 'start_ticks': 41, 'rss_bytes': common.GIB // 2}]
        with self.assertRaises(RuntimeError):
            self.check()

    def test_sample_time_order_limit_and_duration_are_checked(self):
        for value in (True, -0.1, self.limits['timeout_seconds'] + 0.1):
            self.samples[0]['elapsed_seconds'] = value
            with self.subTest(sample_time=value), self.assertRaises(RuntimeError):
                self.check()
        self.samples[0]['elapsed_seconds'] = 0.1
        self.samples.append(copy.deepcopy(self.samples[0]))
        self.samples[1]['elapsed_seconds'] = 0.01
        with self.assertRaisesRegex(RuntimeError, 'sampled command time'):
            self.check()
        self.samples.pop()
        self.receipt['elapsed_seconds'] = 0.01
        with self.assertRaisesRegex(RuntimeError, 'duration predates a sample'):
            self.check()

    def test_semantic_plan_containers_cannot_be_coerced(self):
        plan = {'order': ['Fixture'], 'targets': ['Fixture'],
                'modules': {'Fixture': {'path': 'fixture.v', 'sha256': 'a' * 64, 'imports': []}},
                'proof_acceptance': False, 'full_port_complete': False}
        for key, value in (('order', ('Fixture',)), ('targets', 'Fixture'), ('modules', [('Fixture', {})])):
            bad = {**plan, key: value}
            with self.subTest(container=key), self.assertRaisesRegex(RuntimeError, 'container types'):
                common.checked_plan(bad)


if __name__ == '__main__':
    unittest.main(verbosity=2)
