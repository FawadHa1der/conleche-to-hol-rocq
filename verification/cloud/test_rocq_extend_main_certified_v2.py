#!/usr/bin/env python3
"""Temporary synthetic certificate/consumer fixtures; never real proof evidence.

The imported fixture forbids reads of /workspace/.proof-native. Every process,
proof runner and flock is blocked except a local fake receipt function. The
temporary consumer authorization is labeled synthetic and is never installed.
"""
import sys
sys.dont_write_bytecode = True
import argparse
import copy
from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import rocq_extend_main_certified_v2 as candidate
from test_rocq_main_origin_certificate_v3 import CertificateCase
from test_rocq_extend import GOOD_SUMMARY, put, sha


class ConsumerCase:
    def __init__(self, base):
        self.base = base
        self.old = CertificateCase(base)
        self.old.consumer = Path(candidate.__file__).resolve()
        self.old.paths['consumer_source'] = self.old.consumer
        self.old.mutate('consumer_review', lambda row: row.update(consumer=self.old.reference(self.old.consumer)))
        self.issued = self.old.issue()
        self.certificate = Path(self.issued['certificate'])
        self.plan = copy.deepcopy(self.old.main.plan)
        self.plan.update(schema=1, scope='SYNTHETIC CONSUMER FIXTURE ONLY', module_count=4)
        source = base / 'FixtureD.v'
        source.write_text('(* SYNTHETIC NEW SOURCE; NOT A PROOF *)\n')
        self.plan['order'].append('FixtureD')
        self.plan['targets'] = ['FixtureD']
        self.plan['modules']['FixtureD'] = {'path': str(source), 'sha256': sha(source), 'imports': ['FixtureC']}
        self.plan_path, self.pins_path, self.build = base / 'consumer-plan.json', base / 'consumer-pins.json', base / 'consumer-build'
        self.calls = []
        self.refresh()

    def refresh(self):
        self.plan['module_count'] = len(self.plan['order'])
        put(self.plan_path, self.plan)
        put(self.pins_path, {name: row['sha256'] for name, row in self.plan['modules'].items()})
        self.args = argparse.Namespace(certificate=self.certificate, certificate_sha256=self.issued['certificate_sha256'],
            plan=self.plan_path, plan_sha256=sha(self.plan_path), source_pins=self.pins_path,
            source_pins_sha256=sha(self.pins_path), prefix=self.old.main.prefix, build=self.build, source_root=[self.base])

    @staticmethod
    def replace(path, content):
        path.chmod(0o644)
        path.write_text(content)

    def mutate_after_kernel(self, mode):
        if mode == 'certificate':
            self.replace(self.certificate, self.certificate.read_text() + ' ')
        elif mode == 'tool':
            self.replace(self.old.main.prefix / 'bin/coqc', 'changed fake tool')
        elif mode == 'added_library':
            (self.old.main.prefix / 'lib/added').write_text('changed fake inventory')
        elif mode == 'current_source':
            self.replace(Path(self.plan['modules']['FixtureD']['path']), 'changed new source')
        elif mode == 'staged_source':
            self.replace(self.build / 'FixtureD.v', 'changed staged source')
        elif mode == 'object':
            self.replace(self.build / 'FixtureA.vo', 'changed copied object')
        elif mode == 'copy_record':
            path = self.build / 'copies/FixtureA.json'
            row = candidate.ext.read(path)
            row['certified_module_with_complete_lineage']['complete_main_copy_record']['original_compile_receipt']['receipt_sha256'] = '0' * 64
            self.replace(path, json.dumps(row))
        elif mode == 'snapshot':
            path = next((self.build / 'origin-evidence').rglob('*.json'))
            self.replace(path, path.read_text() + ' ')
        elif mode == 'snapshot_hardlink':
            path = next((self.build / 'origin-evidence').rglob('*.json'))
            (self.base / 'outside-snapshot-link').hardlink_to(path)
        elif mode == 'extra_snapshot_directory':
            (self.build / 'origin-evidence/unexpected-empty').mkdir()
        elif mode == 'object_hardlink':
            (self.base / 'outside-object-link').hardlink_to(self.build / 'FixtureA.vo')
        elif mode == 'same_bytes_new_inode':
            path = self.build / 'FixtureA.vo'
            content = path.read_bytes(); path.unlink(); path.write_bytes(content); path.chmod(0o444)
        elif mode == 'plan':
            self.replace(self.plan_path, self.plan_path.read_text() + ' ')
        elif mode == 'control':
            path = self.build / 'identity.json'
            self.replace(path, path.read_text() + ' ')
        elif mode == 'old_source':
            path = Path(self.old.main.plan['modules']['FixtureC']['path'])
            self.replace(path, 'changed retained Main external source')
        elif mode == 'ultimate_object':
            self.replace(self.old.main.fixture.origin / 'FixtureA.vo', 'changed ultimate compiler output')
        elif mode == 'partial_object':
            self.replace(self.old.main.parent / 'FixtureA.vo', 'changed partial copied output')
        elif mode == 'main_object':
            self.replace(self.old.main.build / 'FixtureA.vo', 'changed Main copied output')
        elif mode == 'source_alias':
            path = Path(self.plan['modules']['FixtureD']['path'])
            target = self.base / 'same-bytes-alias-target.v'
            target.write_bytes(path.read_bytes()); path.unlink(); path.symlink_to(target)
        elif mode == 'directory_alias':
            path = self.build / 'copies'; target = self.base / 'moved-copies'
            path.rename(target); path.symlink_to(target, target_is_directory=True)

    def run(self, mode='pass'):
        def fake(command, cwd, evidence, inputs, outputs, *limits):
            self.calls.append((command, limits))
            tool = Path(command[0]).name
            if tool == 'coqdep':
                if '-sort' in command:
                    log = ' '.join(name + '.v' for name in self.plan['order']) + '\n'
                    if mode == 'bad_sort': log = 'FixtureD.v\n'
                else:
                    log = ''.join(name + '.vo: ' + name + '.v ' + ' '.join(dep + '.vo' for dep in row['imports']) + '\n'
                                  for name, row in self.plan['modules'].items())
                    if mode == 'bad_adjacency':
                        log = log.replace('FixtureB.vo: FixtureB.v FixtureA.vo', 'FixtureB.vo: FixtureB.v')
            elif tool == 'coqc':
                log = ''
                for path in outputs:
                    path.write_text('SYNTHETIC NEW OBJECT; NOT A PROOF: ' + path.name)
            else:
                assert tool == 'coqchk'
                log = GOOD_SUMMARY
                if mode == 'unsafe': log = log.replace('Axioms: <none>', 'Axioms: SyntheticUnsafe')
                if mode == 'missing_summary': log = ''
            attempt, _ = self.old.main.fixture.receipt(command, cwd, inputs, outputs, log)
            self.old.main.fixture.set_policy(attempt, candidate.profile.runner_policy(limits[0], limits[1]))
            assert limits[2] == 7 * candidate.linux_job.GIB
            receipt = candidate.ext.read(attempt / 'receipt.json')
            if mode == tool + '_failure':
                receipt.update(status='command_failed', exit_code=2, failure='synthetic command failure')
                put(attempt / 'receipt.json', receipt)
            if tool == 'coqchk':
                self.mutate_after_kernel(mode)
            return attempt, receipt
        with patch.object(candidate.linux_job, 'run', side_effect=fake), \
                patch.dict(os.environ, {'PATH': os.environ.get('PATH', '')}, clear=True), redirect_stdout(io.StringIO()):
            return candidate.run(self.args)


class ConsumerTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='synthetic-main-certified-consumer-')
        self.addCleanup(self.tmp.cleanup)
        self.base = Path(self.tmp.name)
        for name in ('linux_job.run', 'subprocess.Popen', 'fcntl.flock'):
            guard = patch(name, side_effect=AssertionError('real process/proof/lock forbidden'))
            guard.start(); self.addCleanup(guard.stop)

    def case(self):
        return ConsumerCase(self.base)

    def test_mixed_compile_copy_preserves_both_complete_origins_and_fixed_resources(self):
        c = self.case(); result = c.run()
        self.assertEqual((result['reused_modules'], result['compiled_modules']), (3, 1))
        a = candidate.ext.read(c.build / 'copies/FixtureA.json')['certified_module_with_complete_lineage']
        b = candidate.ext.read(c.build / 'copies/FixtureB.json')['certified_module_with_complete_lineage']
        self.assertEqual(a['kind'], 'original_compiled_partial_then_main_copied')
        self.assertEqual(b['kind'], 'main_compiled')
        for key in ('original_compile_receipt', 'partial_copy_record', 'partial_kernel_receipt', 'partial_certificate'):
            self.assertIn(key, a['complete_main_copy_record'])
        self.assertIn('ultimate_compile_receipt', b)
        policies = {Path(command[0]).name: limits for command, limits in c.calls}
        self.assertEqual(policies['coqc'], (300, 12 * candidate.linux_job.GIB, 7 * candidate.linux_job.GIB))
        self.assertEqual(policies['coqchk'], (3600, 16 * candidate.linux_job.GIB, 7 * candidate.linux_job.GIB))
        self.assertFalse(result['usable_as_origin']); self.assertFalse(result['proof_acceptance']); self.assertFalse(result['full_port_complete'])
        for command_ref in result['commands']:
            row = candidate.ext.read(command_ref['receipt'])
            for path in (c.certificate, c.build / 'request.json', c.build / 'origin-index.json', Path(candidate.__file__)):
                self.assertIn(str(path), row['inputs'])

    def test_all_reused_still_runs_whole_target_kernel(self):
        c = self.case(); c.plan['modules'].pop('FixtureD'); c.plan['order'].remove('FixtureD'); c.plan['targets'] = ['FixtureC']; c.refresh()
        result = c.run()
        self.assertEqual((result['reused_modules'], result['compiled_modules']), (3, 0))
        self.assertEqual([Path(command[0]).name for command, _ in c.calls], ['coqdep', 'coqdep', 'coqchk'])
        self.assertEqual(c.calls[-1][0][-1], 'ConLeche.FixtureC')

    def test_changed_source_invalidates_all_transitive_dependents(self):
        c = self.case(); changed = self.base / 'changed-B.v'; changed.write_text('(* changed synthetic B *)\n')
        c.plan['modules']['FixtureB'].update(path=str(changed), sha256=sha(changed)); c.refresh()
        result = c.run()
        self.assertEqual((result['reused_modules'], result['compiled_modules']), (1, 3))
        self.assertEqual([command[-1] for command, _ in c.calls if Path(command[0]).name == 'coqc'],
                         ['FixtureB.v', 'FixtureC.v', 'FixtureD.v'])

    def test_changed_adjacency_invalidates_transitive_dependents(self):
        c = self.case(); c.plan['modules']['FixtureC']['imports'] = ['FixtureA', 'FixtureB']; c.refresh()
        result = c.run()
        self.assertEqual((result['reused_modules'], result['compiled_modules']), (2, 2))

    def test_actual_sort_and_adjacency_checked_before_copy(self):
        for mode in ('bad_sort', 'bad_adjacency'):
            with self.subTest(mode=mode), tempfile.TemporaryDirectory(prefix='synthetic-main-dep-') as tmp:
                c = ConsumerCase(Path(tmp))
                with self.assertRaises(RuntimeError): c.run(mode)
                self.assertFalse((c.build / 'FixtureA.vo').exists())
                self.assertEqual(candidate.ext.read(c.build / candidate.RESULT_NAME)['status'], 'not_passed')

    def test_failed_commands_and_unsafe_or_missing_kernel_summary_reject(self):
        for mode in ('coqdep_failure', 'coqc_failure', 'coqchk_failure', 'unsafe', 'missing_summary'):
            with self.subTest(mode=mode), tempfile.TemporaryDirectory(prefix='synthetic-main-failure-') as tmp:
                c = ConsumerCase(Path(tmp))
                with self.assertRaises(RuntimeError): c.run(mode)
                self.assertEqual(candidate.ext.read(c.build / candidate.RESULT_NAME)['status'], 'not_passed')

    def test_all_explicit_anchors_required_before_destination(self):
        c = self.case()
        for field in ('certificate_sha256', 'plan_sha256', 'source_pins_sha256'):
            old = getattr(c.args, field)
            for value in (None, '', 'A' * 64, '0' * 64):
                setattr(c.args, field, value)
                with self.subTest(field=field, value=value), self.assertRaises(RuntimeError): c.run()
                self.assertFalse(c.build.exists()); self.assertFalse(c.calls)
            setattr(c.args, field, old)

    def test_absent_concrete_certificate_is_fail_closed(self):
        c = self.case(); c.certificate.unlink()
        with self.assertRaises(FileNotFoundError): c.run()
        self.assertFalse(c.build.exists()); self.assertFalse(c.calls)

    def test_no_resume_no_second_generation_and_no_relocation(self):
        c = self.case(); result = c.run(); result_path = c.build / candidate.RESULT_NAME; digest = sha(result_path)
        with self.assertRaisesRegex(RuntimeError, 'no resume'): c.run()
        self.assertEqual(sha(result_path), digest)
        with self.assertRaises(RuntimeError): candidate.verify_origin(result_path, digest, c.old.main.prefix)
        relocated = self.base / 'relocated-certificate'; c.certificate.parent.rename(relocated)
        with self.assertRaises((RuntimeError, FileNotFoundError)):
            candidate.verify_origin(relocated / c.certificate.name, c.issued['certificate_sha256'], c.old.main.prefix)
        self.assertFalse(result['usable_as_origin'])

    def test_missing_pins_unknown_plan_keys_and_false_flag_types_reject(self):
        c = self.case(); original = copy.deepcopy(c.plan)
        changes = [lambda p: p.update(resume=True), lambda p: p.update(proof_acceptance=0),
                   lambda p: p.update(schema=True), lambda p: p['modules']['FixtureD'].update(oracle=True)]
        for change in changes:
            c.plan = copy.deepcopy(original); change(c.plan); c.refresh()
            with self.assertRaises(RuntimeError): c.run()
            self.assertFalse(c.build.exists())
        c.plan = original; c.refresh(); put(c.pins_path, {}); c.args.source_pins_sha256 = sha(c.pins_path)
        with self.assertRaises(RuntimeError): c.run()

    def test_fixed_historical_exact_source_profiles_are_delegated_unchanged(self):
        p = candidate.profile
        self.assertEqual(candidate.resource_contract()['fixed_main_profile'], p.resource_contract())
        for name, digest in p.LINUX_PENDING_SOURCE_PINS.items():
            self.assertEqual(p.compile_policy(name, digest), p.baseline.compile_policy(name, digest))
        e = p.EXCEPTION
        self.assertEqual(p.compile_policy(e['module'], e['source_sha256']), p.baseline.compile_policy(e['module'], e['source_sha256']))


def add_mutation_test(mode):
    def test(self):
        c = self.case()
        with self.assertRaises((RuntimeError, FileNotFoundError)): c.run(mode)
        self.assertEqual(candidate.ext.read(c.build / candidate.RESULT_NAME)['status'], 'not_passed')
    test.__name__ = 'test_late_' + mode + '_mutation_rejected'
    setattr(ConsumerTests, test.__name__, test)

for _mode in ('certificate', 'tool', 'added_library', 'current_source', 'staged_source', 'object',
              'copy_record', 'snapshot', 'snapshot_hardlink', 'extra_snapshot_directory', 'object_hardlink',
              'same_bytes_new_inode', 'plan', 'control', 'old_source', 'ultimate_object', 'partial_object',
              'main_object', 'source_alias', 'directory_alias'):
    add_mutation_test(_mode)

if __name__ == '__main__':
    unittest.main()
