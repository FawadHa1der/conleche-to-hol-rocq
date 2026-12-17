"""Run source checks and negative mutations without executing any proof commands."""
from copy import deepcopy
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import hol_irun_schedule_exit as monitor
import hol_knot_irun_schedule as schedule


class Schedule(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.prior = schedule.catalogue_prior()
        cls.full, cls.before, *_ = schedule.previous.selection(cls.prior, {}, 715)
        cls.plan, cls.files, cls.units, cls.opens = schedule.selection(cls.prior, {}, 715)
        cls.missing = [r for r in cls.full['ordered_sources'] if r['order'] in schedule.DEFER]

    def test_full_inventory(self):
        preview = schedule.static_preview()
        self.assertEqual((preview['sources'], preview['units'], preview['exports'],
                          preview['declarations'], preview['contiguous_through']), (144, 146, 447, 42, 602))
        self.assertEqual(preview['deferred_orders'], [603, 604, 606, 612])
        self.assertFalse(preview['full_port_complete'] or preview['proof_acceptance'])
        self.assertEqual(self.full['inputs'], self.plan['inputs'])
        self.assertEqual(len(self.plan['inputs']), 353)
        self.assertEqual([r['unit'] for r in self.missing][:1], ['Source_container_generated_history'])
        self.assertEqual(set(self.before) - set(self.files),
                         {r['unit'].lower() + '.ml' for r in self.missing})
        self.assertEqual([r for r in self.full['ordered_sources'] if r not in self.missing],
                         self.plan['ordered_sources'])
        for key in ('expected_exact_exports', 'expected_exact_declaration_bindings'):
            self.assertEqual([r for r in self.full[key] if r['unit'] in self.opens], self.plan[key])

    def test_source_and_staged_bytes(self):
        allowed = {schedule.tactics.FILE, schedule.irun.AUDITOR.lower() + '.ml'}
        self.assertEqual({k for k in self.files if self.files[k] != self.before[k]}, allowed)
        with tempfile.TemporaryDirectory() as root:
            build = Path(root)
            for name, data in self.files.items():
                (build/name).write_bytes(data)
            schedule.staged_bindings(build, self.plan)
            name = self.units[35].lower() + '.ml'
            (build/name).write_bytes(self.files[name] + b' ')
            with self.assertRaisesRegex(ValueError, 'wrong staged proof'):
                schedule.staged_bindings(build, self.plan)

    def test_original_and_deferred_ids(self):
        original = deepcopy(self.full)
        original['ordered_sources'][35]['source']['sha256'] = 'a' * 64
        with self.assertRaises(ValueError):
            schedule.project(original)
        for mutate in (lambda p: p['deferred_orders'].pop(),
                       lambda p: p['ordered_sources'].reverse(),
                       lambda p: p['expected_exact_exports'].pop(),
                       lambda p: p['expected_exact_declaration_bindings'].pop(),
                       lambda p: p['ordered_sources'].append(self.missing[0]),
                       lambda p: p['ordered_sources'][35].update(order=603),
                       lambda p: p['inputs'].popitem(),
                       lambda p: p.update(full_port_complete=True)):
            bad = deepcopy(self.plan)
            mutate(bad)
            with self.assertRaises(ValueError):
                schedule.execution_view(bad)
        with self.assertRaises(ValueError):
            schedule.selection(self.prior, {}, 711)

    def test_registry_positions(self):
        dense = schedule.execution_view(self.plan)
        self.assertNotEqual(self.plan['ordered_sources'][35]['order'], 603)
        self.assertEqual(dense['ordered_sources'][35]['order'], 603)
        self.assertEqual(dense['ordered_sources'][35]['unit'], self.plan['ordered_sources'][35]['unit'])
        self.assertEqual(schedule.irun.audit.names(dense), schedule.irun.audit.names(self.plan))
        self.assertEqual(self.files[schedule.irun.AUDITOR.lower()+'.ml'], schedule.irun.render(dense))
        self.assertEqual(schedule.irun.continuation(dense, self.units),
                         schedule.irun.continuation(self.plan, self.units))
        self.assertEqual(schedule.digest(self.plan), schedule.PLAN)

    def test_monitor_argv(self):
        controls = schedule.controls()
        self.assertEqual(len(controls), 6)
        self.assertEqual(set(controls) - set(schedule.retry.controls()),
                         {str(schedule.CLOUD / Path(p).name) for p in (monitor.MONITOR, monitor.DRIVER)})
        argv = ['python3', '-B', '-u', monitor.DRIVER, '--execute']
        self.assertEqual(monitor._execution(argv).RESULT, {monitor.DRIVER: 'knot-result.json'})
        with self.assertRaises(ValueError):
            monitor._execution(argv[:-1] + ['--check'])
        with self.assertRaises(ValueError):
            monitor._execution(argv + ['--execute'])

    def test_reconstruction_uses_the_exact_schedule(self):
        def check(build, first, last, prepare, audit, origin):
            self.assertEqual((first, last), (568,715))
            self.assertIs(audit, schedule.audit_run)
            self.assertIs(prepare, schedule.prepare)
            return dict(sources=144, proof_acceptance=False, full_port_complete=False)
        with patch.object(schedule.current, 'reconstruct', side_effect=check):
            report = schedule.reconstruct(Path('test'), 715, schedule.prepare, {})
        self.assertEqual(report['deferred_orders'], [603,604,606,612])
        self.assertEqual(report['relation_witnesses'], 3)
        self.assertEqual(report['contiguous_through'], 602)


if __name__ == '__main__':
    unittest.main()
