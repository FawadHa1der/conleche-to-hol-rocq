#!/usr/bin/env python3
"""Fake-only partial-origin extension tests; process creation/lock forbidden."""
import copy
import io
import os
from pathlib import Path
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from unittest.mock import patch

import rocq_extend_partial as candidate
from test_rocq_extend import Fixture, GOOD_SUMMARY, put, sha

class PartialExtensionTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='synthetic-rocq-partial-extension-')
        self.addCleanup(self.tmp.cleanup)
        self.fixture = Fixture(Path(self.tmp.name))
        (self.fixture.origin / 'compiled/FixtureB.json').unlink()
        self.fixture.resultpath.unlink()
        self.partial_build = self.fixture.base / 'partial'
        for target in ('rocq_extend_partial.linux_job.run', 'subprocess.Popen', 'fcntl.flock'):
            blocker = patch(target, side_effect=AssertionError('real runner/process/lock forbidden'))
            blocker.start()
            self.addCleanup(blocker.stop)
        candidate.partial.prepare(self.fixture.origin, self.fixture.identitysha, self.fixture.prefix, self.partial_build, 1)
        def kernel(command, cwd, evidence, inputs, outputs, *limits):
            self.assertEqual(Path(command[0]).name, 'coqchk')
            attempt, _ = self.fixture.receipt(command, cwd, inputs, outputs, GOOD_SUMMARY)
            return attempt, candidate.ext.read(attempt / 'receipt.json')
        with patch.object(candidate.linux_job, 'run', side_effect=kernel), patch.dict(os.environ, {'PATH': os.environ.get('PATH', '')}, clear=True):
            candidate.partial.execute(self.partial_build, sha(self.partial_build / 'preflight.json'), self.fixture.prefix)
        self.certificate = self.partial_build / 'partial-result.json'
        self.certificate_sha = sha(self.certificate)

    def verify_origin(self):
        return candidate.verify_origin(self.certificate, self.certificate_sha, self.fixture.prefix)

    def run_extension(self, mode='pass', all_reused=False, expected_failure=False):
        plan = copy.deepcopy(self.fixture.plan)
        if all_reused:
            plan['order'], plan['targets'] = ['FixtureA'], ['FixtureA']
            plan['modules'] = {'FixtureA': plan['modules']['FixtureA']}
        else:
            # B has an unverified old object in the original failed build but
            # was never certified. Even unchanged B MUST compile here.
            source = self.fixture.base / 'FixtureC.v'
            source.write_text('(* synthetic new source; never actually compiled *)\n')
            plan['order'].append('FixtureC')
            plan['targets'] = ['FixtureC']
            plan['modules']['FixtureC'] = {'path': str(source), 'sha256': sha(source), 'imports': ['FixtureB']}
        self.planpath, self.pinpath = self.fixture.base / 'next-plan.json', self.fixture.base / 'next-pins.json'
        put(self.planpath, plan)
        put(self.pinpath, {n: r['sha256'] for n, r in plan['modules'].items()})
        self.build = self.fixture.base / 'next-build'
        calls = []
        def mutate(path, content):
            path.chmod(0o644)
            path.write_text(content)
        def run(command, cwd, evidence, inputs, outputs, *limits):
            calls.append(command)
            tool = Path(command[0]).name
            if tool == 'coqdep':
                if '-sort' in command:
                    log = ' '.join(n + '.v' for n in plan['order']) + '\n'
                else:
                    log = ''.join(n + '.vo: ' + n + '.v ' + ' '.join(d + '.vo' for d in plan['modules'][n]['imports']) + '\n' for n in plan['order'])
                    if mode == 'bad_adjacency':
                        log = log.replace('FixtureB.vo: FixtureB.v FixtureA.vo', 'FixtureB.vo: FixtureB.v')
            elif tool == 'coqc':
                log = ''
                for path in outputs:
                    path.write_text('SYNTHETIC NEW OBJECT; NOT A PROOF: ' + path.name)
            else:
                self.assertEqual(tool, 'coqchk')
                log = GOOD_SUMMARY
                if mode == 'unsafe':
                    log = log.replace('Axioms: <none>', 'Axioms: SyntheticUnsafe')
                elif mode == 'new_object':
                    mutate(self.build / 'FixtureA.vo', 'changed new copied object')
                elif mode == 'new_source':
                    Path(plan['modules']['FixtureC']['path']).write_text('changed new working source')
                elif mode == 'new_copy_record':
                    path = self.build / 'copies/FixtureA.json'
                    row = candidate.ext.read(path)
                    row['original_compile_receipt']['receipt_sha256'] = '0' * 64
                    mutate(path, __import__('json').dumps(row))
                elif mode == 'new_dependency_record':
                    path = self.build / 'dependency-adjacency.json'
                    row = candidate.ext.read(path)
                    row['imports']['FixtureB'] = []
                    mutate(path, __import__('json').dumps(row))
                elif mode == 'original_object':
                    (self.fixture.origin / 'FixtureA.vo').write_text('changed ultimate compiled object')
                elif mode == 'partial_object':
                    mutate(self.partial_build / 'FixtureA.vo', 'changed partial copied object')
                elif mode == 'partial_copy_record':
                    path = self.partial_build / 'copies/FixtureA.json'
                    row = candidate.ext.read(path)
                    row['prerequisites'] = {'Unverified': {}}
                    mutate(path, __import__('json').dumps(row))
                elif mode == 'partial_certificate':
                    row = candidate.ext.read(self.certificate)
                    row['source_modules'] = 2
                    mutate(self.certificate, __import__('json').dumps(row))
                elif mode == 'new_pins':
                    put(self.pinpath, {'FixtureA': '0' * 64})
            attempt, _ = self.fixture.receipt(command, cwd, inputs, outputs, log)
            receipt = candidate.ext.read(attempt / 'receipt.json')
            if tool == 'coqchk' and mode == 'failure':
                receipt['status'], receipt['exit_code'], receipt['failure'] = 'command_failed', 2, 'synthetic failure'
                put(attempt / 'receipt.json', receipt)
            return attempt, receipt
        argv = ['rocq_extend_partial.py', '--partial-result', str(self.certificate), '--partial-result-sha256', self.certificate_sha,
                '--plan', str(self.planpath), '--source-pins', str(self.pinpath), '--prefix', str(self.fixture.prefix),
                '--build', str(self.build), '--source-root', str(self.fixture.base)]
        with patch.object(sys, 'argv', argv), patch.object(candidate.linux_job, 'run', side_effect=run), patch.dict(os.environ, {'PATH': os.environ.get('PATH', '')}, clear=True), redirect_stdout(io.StringIO()):
            if expected_failure:
                with self.assertRaises(RuntimeError): candidate.main()
            else:
                candidate.main()
        return candidate.ext.read(self.build / 'partial-extension-result.json'), calls, argv

    def test_strict_origin_preserves_entire_three_stage_lineage(self):
        origin = self.verify_origin()
        old = origin['modules']['FixtureA']
        self.assertEqual(set(origin['modules']), {'FixtureA'})
        self.assertTrue(Path(old['original_compile_receipt']['receipt']).is_relative_to(self.fixture.origin))
        self.assertEqual(old['partial_copy_record']['path'], str(self.partial_build / 'copies/FixtureA.json'))
        self.assertEqual(origin['partial_kernel_receipt'], candidate.ext.read(self.certificate)['kernel_receipt'])
        self.assertEqual(origin['original_identity_sha256'], self.fixture.identitysha)

    def test_explicit_certificate_anchor_required(self):
        for digest in ('', None, '0' * 64):
            with self.assertRaises(RuntimeError): candidate.verify_origin(self.certificate, digest, self.fixture.prefix)

    def test_not_passed_certificate_is_not_an_origin(self):
        row = candidate.ext.read(self.certificate)
        row['status'] = 'not_passed'
        self.certificate.chmod(0o644)
        put(self.certificate, row)
        with self.assertRaises(RuntimeError): candidate.verify_origin(self.certificate, sha(self.certificate), self.fixture.prefix)

    def test_missing_partial_kernel_receipt_refused(self):
        Path(candidate.ext.read(self.certificate)['kernel_receipt']['receipt']).unlink()
        with self.assertRaises(FileNotFoundError): self.verify_origin()

    def test_complete_extension_compiles_failed_and_new_targets(self):
        result, calls, _ = self.run_extension()
        self.assertEqual(result['status'], 'partial_origin_extension_recursive_kernel_check_passed')
        self.assertEqual((result['reused_modules'], result['compiled_modules']), (1, 2))
        self.assertEqual([c[-1] for c in calls if Path(c[0]).name == 'coqc'], ['FixtureB.v', 'FixtureC.v'])
        self.assertEqual(calls[-1][-1], 'ConLeche.FixtureC')
        copied = candidate.ext.read(self.build / 'copies/FixtureA.json')
        for key in ('original_compile_receipt', 'original_compile_marker', 'partial_copy_record', 'partial_kernel_receipt', 'partial_certificate', 'partial_preflight'):
            self.assertIn(key, copied)
        self.assertFalse(result['proof_acceptance'])
        self.assertFalse(result['full_port_complete'])

    def test_whole_target_kernel_is_mandatory_even_if_all_objects_reused(self):
        result, calls, _ = self.run_extension(all_reused=True)
        self.assertEqual(result['compiled_modules'], 0)
        self.assertEqual([Path(c[0]).name for c in calls], ['coqdep', 'coqdep', 'coqchk'])
        self.assertEqual(calls[-1][-1], 'ConLeche.FixtureA')

    def test_actual_adjacency_must_agree_before_copy_or_compile(self):
        result, calls, _ = self.run_extension('bad_adjacency', expected_failure=True)
        self.assertEqual(result['status'], 'not_passed')
        self.assertFalse((self.build / 'FixtureA.vo').exists())
        self.assertFalse(any(Path(c[0]).name == 'coqc' for c in calls))

    def test_kernel_failure_does_not_accept_extension(self):
        result, _, _ = self.run_extension('failure', expected_failure=True)
        self.assertEqual(result['status'], 'not_passed')

    def test_unsafe_kernel_output_does_not_accept_extension(self):
        result, _, _ = self.run_extension('unsafe', expected_failure=True)
        self.assertEqual(result['status'], 'not_passed')

    def test_post_kernel_new_object_mutation_refused(self):
        result, _, _ = self.run_extension('new_object', expected_failure=True)
        self.assertEqual(result['status'], 'not_passed')

    def test_post_kernel_new_source_mutation_refused(self):
        result, _, _ = self.run_extension('new_source', expected_failure=True)
        self.assertEqual(result['status'], 'not_passed')

    def test_post_kernel_ultimate_compile_lineage_mutation_refused(self):
        result, _, _ = self.run_extension('new_copy_record', expected_failure=True)
        self.assertEqual(result['status'], 'not_passed')

    def test_post_kernel_dependency_record_mutation_refused(self):
        result, _, _ = self.run_extension('new_dependency_record', expected_failure=True)
        self.assertEqual(result['status'], 'not_passed')

    def test_post_kernel_original_object_mutation_refused(self):
        result, _, _ = self.run_extension('original_object', expected_failure=True)
        self.assertEqual(result['status'], 'not_passed')

    def test_post_kernel_partial_object_mutation_refused(self):
        result, _, _ = self.run_extension('partial_object', expected_failure=True)
        self.assertEqual(result['status'], 'not_passed')

    def test_post_kernel_partial_copy_record_mutation_refused(self):
        result, _, _ = self.run_extension('partial_copy_record', expected_failure=True)
        self.assertEqual(result['status'], 'not_passed')

    def test_post_kernel_partial_certificate_mutation_refused(self):
        result, _, _ = self.run_extension('partial_certificate', expected_failure=True)
        self.assertEqual(result['status'], 'not_passed')

    def test_post_kernel_new_pin_mutation_refused(self):
        result, _, _ = self.run_extension('new_pins', expected_failure=True)
        self.assertEqual(result['status'], 'not_passed')

    def test_no_resume_or_chained_origin(self):
        result, _, argv = self.run_extension()
        result_path = self.build / 'partial-extension-result.json'
        original_hash = sha(result_path)
        with patch.object(sys, 'argv', argv), self.assertRaises(FileExistsError): candidate.main()
        self.assertEqual(sha(result_path), original_hash)
        with self.assertRaisesRegex(RuntimeError, 'explicit partial certificate path'):
            candidate.verify_origin(result_path, original_hash, self.fixture.prefix)

if __name__ == '__main__':
    unittest.main(verbosity=2)
