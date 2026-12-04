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

import rocq_extend_main_partial as candidate
from test_rocq_extend import Fixture, GOOD_SUMMARY, put, sha

class PartialExtensionTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='synthetic-rocq-partial-extension-')
        self.addCleanup(self.tmp.cleanup)
        self.fixture = Fixture(Path(self.tmp.name))
        (self.fixture.origin / 'compiled/FixtureB.json').unlink()
        self.fixture.resultpath.unlink()
        self.partial_build = self.fixture.base / 'partial'
        for target in ('rocq_extend_main_partial.linux_job.run', 'subprocess.Popen', 'fcntl.flock'):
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

    def run_extension(self, mode='pass', all_reused=False, expected_failure=False, exact_target=False, pending_target=None):
        plan = copy.deepcopy(self.fixture.plan)
        if all_reused:
            plan['order'], plan['targets'] = ['FixtureA'], ['FixtureA']
            plan['modules'] = {'FixtureA': plan['modules']['FixtureA']}
        else:
            # B has an unverified old object in the original failed build but
            # was never certified. Even unchanged B MUST compile here.
            new_name = pending_target or (candidate.EXCEPTION['module'] if exact_target else 'FixtureC')
            source = self.fixture.base / (new_name + '.v')
            if exact_target or pending_target:
                source.write_bytes((candidate.ext.ROOT / 'rocq' / (new_name + '.v')).read_bytes())
            else:
                source.write_text('(* synthetic new source; never actually compiled *)\n')
            plan['order'].append(new_name)
            plan['targets'] = [new_name]
            plan['modules'][new_name] = {'path': str(source), 'sha256': sha(source), 'imports': ['FixtureB']}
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
                elif mode == 'new_request':
                    path = self.build / 'request.json'
                    row = candidate.ext.read(path)
                    row['compile_rss_gib'] = 4
                    mutate(path, __import__('json').dumps(row))
                elif mode == 'original_identity':
                    path = self.fixture.origin / 'identity.json'
                    row = candidate.ext.read(path)
                    row['runtime']['ROCQLIB'] = '/unreviewed'
                    mutate(path, __import__('json').dumps(row))
            attempt, _ = self.fixture.receipt(command, cwd, inputs, outputs, log)
            receipt = candidate.ext.read(attempt / 'receipt.json')
            receipt['policy'] = candidate.runner_policy(limits[0], limits[1])
            self.assertEqual(limits[2], 7 * candidate.linux_job.GIB)
            request = candidate.ext.read(attempt / 'request.json')
            request['policy'] = receipt['policy']
            put(attempt / 'request.json', request)
            receipt['evidence_files']['request.json'] = sha(attempt / 'request.json')
            put(attempt / 'receipt.json', receipt)
            if tool == 'coqchk' and mode == 'failure':
                receipt['status'], receipt['exit_code'], receipt['failure'] = 'command_failed', 2, 'synthetic failure'
                put(attempt / 'receipt.json', receipt)
            return attempt, receipt
        argv = ['rocq_extend_main_partial.py', '--partial-result', str(self.certificate), '--partial-result-sha256', self.certificate_sha,
                '--plan', str(self.planpath), '--source-pins', str(self.pinpath), '--prefix', str(self.fixture.prefix),
                '--build', str(self.build), '--source-root', str(self.fixture.base)]
        with patch.object(sys, 'argv', argv), patch.object(candidate.linux_job, 'run', side_effect=run), patch.dict(os.environ, {'PATH': os.environ.get('PATH', '')}, clear=True), redirect_stdout(io.StringIO()):
            if expected_failure:
                with self.assertRaises(RuntimeError): candidate.main()
            else:
                candidate.main()
        return candidate.ext.read(self.build / 'main-partial-extension-result.json'), calls, argv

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
        result_path = self.build / 'main-partial-extension-result.json'
        original_hash = sha(result_path)
        with patch.object(sys, 'argv', argv), self.assertRaises(FileExistsError): candidate.main()
        self.assertEqual(sha(result_path), original_hash)
        with self.assertRaisesRegex(RuntimeError, 'explicit partial certificate path'):
            candidate.verify_origin(result_path, original_hash, self.fixture.prefix)


    def test_exact_source_dispatch_and_replay_use_512_mib(self):
        result, calls, _ = self.run_extension(exact_target=True)
        name = candidate.EXCEPTION['module']
        marker = candidate.ext.read(self.build / 'compiled' / (name + '.json'))
        receipt = candidate.ext.read(marker['receipt'])
        self.assertEqual(receipt['policy'], candidate.runner_policy(45, 512 * 1024**2))
        self.assertEqual(marker['resource_policy'], receipt['policy'])
        self.assertEqual(result['status'], 'partial_origin_extension_recursive_kernel_check_passed')

    def assert_pending_dispatch(self, name):
        result, calls, _ = self.run_extension(pending_target=name)
        marker = candidate.ext.read(self.build / 'compiled' / (name + '.json'))
        receipt = candidate.ext.read(marker['receipt'])
        self.assertEqual(receipt['policy'], candidate.runner_policy(45, candidate.linux_job.GIB))
        self.assertEqual(marker['resource_policy'], receipt['policy'])
        self.assertEqual(result['status'], 'partial_origin_extension_recursive_kernel_check_passed')

    def test_exact_pending_dispatch_1(self):
        self.assert_pending_dispatch('AguaLTypedNameStringInternModel')

    def test_exact_pending_dispatch_2(self):
        self.assert_pending_dispatch('AguaLTypedNameStringInternPush')

    def test_exact_pending_dispatch_3(self):
        self.assert_pending_dispatch('AguaLTypedNameStringInternSlices')

    def test_exact_pending_dispatch_4(self):
        self.assert_pending_dispatch('AguaLTypedNameStringInternPushWF')

    def test_exact_pending_dispatch_5(self):
        self.assert_pending_dispatch('AguaLFrontTypedStringQuery')

    def test_exact_pending_dispatch_6(self):
        self.assert_pending_dispatch('AguaLFrontTypedStringLoaded')

    def test_profile_is_bound_to_all_controls_and_terminal_result(self):
        result, calls, _ = self.run_extension()
        contract = candidate.resource_contract()
        identity = candidate.ext.read(self.build / 'identity.json')
        request = candidate.ext.read(self.build / 'request.json')
        for row in (result, identity, request):
            self.assertEqual(row['resource_contract'], contract)
        self.assertEqual(identity['request_sha256'], sha(self.build / 'request.json'))
        for ref in result['commands']:
            receipt = candidate.ext.read(ref['receipt'])
            self.assertEqual(receipt['inputs'][str(self.build / 'request.json')], identity['request_sha256'])
            self.assertEqual(receipt['inputs'][str(self.build / 'identity.json')], sha(self.build / 'identity.json'))
        self.assertEqual(result['schema'], 'rocq_main_partial_extension_result_v1')

    def test_main_dispatch_and_replay_bind_ordinary12_kernel16_and_pinned_baseline(self):
        result, calls, _ = self.run_extension()
        identity = candidate.ext.read(self.build / 'identity.json')
        request = candidate.ext.read(self.build / 'request.json')
        self.assertEqual(identity['schema'], 'rocq_main_partial_extension_identity_v1')
        self.assertEqual(identity['pinned_helpers']['rocq_extend_partial_v3.py'], candidate.PINNED['rocq_extend_partial_v3.py'])
        self.assertEqual(result['driver_sha256'], candidate.SELF_SHA)
        self.assertEqual((request['compile_rss_gib'], request['audit_rss_gib']), (12, 16))
        for ref in result['commands']:
            receipt = candidate.ext.read(ref['receipt'])
            self.assertEqual(receipt['inputs'][str(candidate.CLOUD / 'rocq_extend_main_partial.py')], candidate.SELF_SHA)
            self.assertEqual(receipt['inputs'][str(candidate.CLOUD / 'rocq_extend_partial_v3.py')], candidate.PINNED['rocq_extend_partial_v3.py'])
            if ref['label'].startswith('compile_'):
                self.assertEqual(receipt['policy'], candidate.runner_policy(300, 12*candidate.linux_job.GIB))
            elif ref['label'] == 'recursive_kernel':
                self.assertEqual(receipt['policy'], candidate.runner_policy(3600, 16*candidate.linux_job.GIB))

    def test_mutated_hash_bound_request_control_is_refused(self):
        result, _, _ = self.run_extension('new_request', expected_failure=True)
        self.assertEqual(result['status'], 'not_passed')

    def test_mutated_original_identity_is_refused(self):
        result, _, _ = self.run_extension('original_identity', expected_failure=True)
        self.assertEqual(result['status'], 'not_passed')

    def test_older_completed_verifier_explicitly_does_not_support_main_driver(self):
        self.run_extension()
        import review_rocq_extension_v3 as reviewer
        with self.assertRaisesRegex(RuntimeError, 'unsupported result filename or frozen driver'):
            reviewer.verify_completed_extension(self.build / 'main-partial-extension-result.json',
                sha(self.build / 'main-partial-extension-result.json'), sha(self.build / 'identity.json'),
                sha(self.build / 'request.json'), self.fixture.prefix)

class ExactPolicyTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='synthetic-rocq-policy-')
        self.addCleanup(self.tmp.cleanup)
        for target in ('rocq_extend_main_partial.linux_job.run', 'subprocess.Popen', 'fcntl.flock'):
            blocker = patch(target, side_effect=AssertionError('real runner/process/lock forbidden'))
            blocker.start()
            self.addCleanup(blocker.stop)
        self.base = Path(self.tmp.name)

    def test_only_exact_pair_gets_512_mib(self):
        name, digest = candidate.EXCEPTION['module'], candidate.EXCEPTION['source_sha256']
        self.assertEqual(candidate.compile_policy(name, digest), candidate.runner_policy(45, 512 * 1024**2))
        for other_digest in ('0' * 64, '1' + digest[1:]):
            self.assertEqual(candidate.compile_policy(name, other_digest), candidate.runner_policy(45, 384 * 1024**2))
        for other_name in candidate.ext.fresh.PUSH + candidate.ext.fresh.WRITER:
            if other_name != name:
                self.assertEqual(candidate.compile_policy(other_name, digest), candidate.runner_policy(45, 384 * 1024**2))
                self.assertEqual(candidate.compile_policy(other_name, '0' * 64), candidate.runner_policy(45, 384 * 1024**2))
        self.assertEqual(candidate.compile_policy('OrdinaryModule', digest), candidate.runner_policy(300, 12 * candidate.linux_job.GIB))

    def test_malformed_hash_cannot_select_policy(self):
        for digest in (None, '', '0'*63, 'A'*64):
            with self.assertRaises(RuntimeError): candidate.compile_policy(candidate.EXCEPTION['module'], digest)

    def test_main_profile_construction_never_mutates_frozen_profile_or_pending_contract(self):
        before = copy.deepcopy(candidate.baseline.resource_contract())
        actual = candidate.resource_contract()
        self.assertEqual(candidate.baseline.PROFILE['compile_rss_gib'], 4)
        self.assertEqual(candidate.baseline.PROFILE['audit_rss_gib'], 4)
        for key in ('exact_source_exception', 'linux_pending_source_exceptions', 'dependency_policy', 'historical_compile_policy'):
            self.assertEqual(actual[key], before[key])
        actual['exact_source_exception']['rss_cap_bytes'] = 1
        actual['fixed_arguments']['reserve_gib'] = 0
        self.assertEqual(candidate.baseline.resource_contract(), before)

    def test_resume_cli_is_unsupported_before_any_new_build(self):
        argv = ['rocq_extend_main_partial.py', '--partial-result', '/unused', '--partial-result-sha256', '0'*64,
                '--plan', '/unused', '--source-pins', '/unused', '--prefix', '/unused', '--build', str(self.base/'build'), '--resume']
        with patch.object(sys, 'argv', argv), redirect_stdout(io.StringIO()), \
                __import__('contextlib').redirect_stderr(io.StringIO()), self.assertRaises(SystemExit): candidate.main()
        self.assertFalse((self.base/'build').exists())

    def test_ordinary_self_consistent_4_or_16gib_receipt_and_marker_forgery_refused(self):
        initial = self.base
        for index, cap in enumerate((4, 16)):
            self.base = initial / str(index)
            fixture, build, plan, path, policy = self.policy_receipt('OrdinaryModule')
            self.assertEqual(policy, candidate.runner_policy(300, 12*candidate.linux_job.GIB))
            policy['rss_cap_bytes'] = cap*candidate.linux_job.GIB
            marker = candidate.ext.read(path)
            marker['resource_policy'] = policy
            put(path, marker)
            fixture.rehash_linked_receipt(path, lambda row: row.update(policy=policy))
            with self.assertRaisesRegex(RuntimeError, 'expected resource policy'):
                self.check_modules(fixture, build, plan)
        self.base = initial

    def test_fixed_cli_profile_cannot_be_relaxed(self):
        for argument, value in (('reserve-gib', '6'), ('reserve-gib', 'nan'), ('compile-rss-gib', '8'),
                                ('compile-seconds', '301'), ('audit-rss-gib', '4'), ('audit-seconds', '3601')):
            argv = ['rocq_extend_main_partial.py', '--partial-result', '/unused', '--partial-result-sha256', '0'*64,
                    '--plan', '/unused', '--source-pins', '/unused', '--prefix', '/unused', '--build', str(self.base / 'build'),
                    '--' + argument, value]
            with patch.object(sys, 'argv', argv), self.assertRaisesRegex(RuntimeError, 'fixed reviewed resource profile'):
                candidate.main()
            self.assertFalse((self.base / 'build').exists())

    def policy_receipt(self, module, exact_source=False):
        (self.base / module).mkdir(parents=True)
        fixture = Fixture(self.base / module)
        build = fixture.base / 'destination'
        build.mkdir()
        source = build / (module + '.v')
        if exact_source:
            real = candidate.ext.ROOT / 'rocq' / (module + '.v')
            source.write_bytes(real.read_bytes())
            expected = candidate.EXCEPTION['source_sha256'] if module == candidate.EXCEPTION['module'] else candidate.LINUX_PENDING_SOURCE_PINS[module]
            self.assertEqual(sha(source), expected)
        else:
            source.write_text('(* synthetic policy verification fixture; never compiled *)')
        obj = build / (module + '.vo')
        obj.write_text('SYNTHETIC OBJECT; NOT A PROOF')
        plan = {'order': [module], 'targets': [module], 'modules': {module: {'sha256': sha(source), 'imports': []}}}
        policy = candidate.compile_policy(module, sha(source))
        command = [str(fixture.tools['coqc']), '-q', '-R', '.', 'ConLeche', module + '.v']
        attempt, ref = fixture.receipt(command, build, [source], [obj], '')
        path = build / 'compiled' / (module + '.json')
        marker = {'module': module, 'source_sha256': sha(source), 'object_sha256': sha(obj), 'dependencies': {},
                  'kind': 'compiled', 'resource_policy': policy, 'proof_acceptance': False, 'full_port_complete': False, **ref}
        put(path, marker)
        fixture.rehash_linked_receipt(path, lambda row: row.update(policy=policy))
        return fixture, build, plan, path, policy

    def check_modules(self, fixture, build, plan):
        candidate.verify_modules(plan, build, {'tool_sha256': fixture.identity['tool_sha256']}, set(), fixture.tools, [])

    def test_correct_exact_source_policy_receipt_passes(self):
        fixture, build, plan, path, policy = self.policy_receipt(candidate.EXCEPTION['module'], True)
        self.assertEqual(policy['rss_cap_bytes'], 512 * 1024**2)
        self.check_modules(fixture, build, plan)

    def test_correct_nonmatching_source_retains_old_cap(self):
        fixture, build, plan, path, policy = self.policy_receipt(candidate.EXCEPTION['module'])
        self.assertEqual(policy['rss_cap_bytes'], 384 * 1024**2)
        self.check_modules(fixture, build, plan)

    def test_self_consistent_request_and_receipt_policy_tampering_refused(self):
        fixtures = [(candidate.EXCEPTION['module'], True, 'rss_cap_bytes', 1024 * 1024**2),
                    (candidate.EXCEPTION['module'], True, 'timeout_seconds', 46),
                    (candidate.EXCEPTION['module'], True, 'reserve_bytes', 6 * candidate.linux_job.GIB),
                    (candidate.EXCEPTION['module'], True, 'sampling_seconds', 1.0),
                    (candidate.EXCEPTION['module'], False, 'rss_cap_bytes', 512 * 1024**2),
                    (candidate.ext.fresh.WRITER[1], False, 'rss_cap_bytes', 512 * 1024**2)]
        initial = self.base
        for index, (name, exact, key, value) in enumerate(fixtures):
            with self.subTest(module=name, exact=exact, changed=key):
                self.base = initial / str(index)
                fixture, build, plan, path, policy = self.policy_receipt(name, exact)
                policy[key] = value
                # Internally consistent forged request/receipt AND marker: the
                # selector must independently reject this, not mere disagreement.
                marker = candidate.ext.read(path)
                marker['resource_policy'] = policy
                put(path, marker)
                fixture.rehash_linked_receipt(path, lambda row: row.update(policy=policy))
                with self.assertRaisesRegex(RuntimeError, 'expected resource policy'):
                    self.check_modules(fixture, build, plan)
        self.base = initial

    def test_marker_policy_must_match(self):
        fixture, build, plan, path, policy = self.policy_receipt(candidate.EXCEPTION['module'], True)
        marker = candidate.ext.read(path)
        marker['resource_policy']['rss_cap_bytes'] *= 2
        put(path, marker)
        with self.assertRaisesRegex(RuntimeError, 'compile marker differs'):
            self.check_modules(fixture, build, plan)

    def test_changed_staged_source_cannot_gain_exception(self):
        fixture, build, plan, path, policy = self.policy_receipt(candidate.EXCEPTION['module'], True)
        (build / (candidate.EXCEPTION['module'] + '.v')).write_text('changed')
        with self.assertRaisesRegex(RuntimeError, 'destination source/object'):
            self.check_modules(fixture, build, plan)

    def test_all_six_exact_pending_pairs_and_cross_names(self):
        pins = candidate.LINUX_PENDING_SOURCE_PINS
        self.assertEqual(set(pins), set(candidate.ext.fresh.PUSH + candidate.ext.fresh.WRITER) - {candidate.EXCEPTION['module']})
        complete = candidate.ext.read(candidate.CLOUD / 'push-writer-repair-linux-source-pins-v2.json')
        for name, digest in pins.items():
            self.assertEqual(digest, complete[name])
            self.assertEqual(candidate.compile_policy(name, digest), candidate.runner_policy(45, candidate.linux_job.GIB))
            wrong = ('0' if digest[0] != '0' else '1') + digest[1:]
            self.assertEqual(candidate.compile_policy(name, wrong), candidate.runner_policy(45, 384 * 1024**2))
            for other, other_digest in pins.items():
                if other != name:
                    self.assertEqual(candidate.compile_policy(other, digest), candidate.runner_policy(45, 384 * 1024**2))
            self.assertEqual(candidate.compile_policy(candidate.EXCEPTION['module'], digest), candidate.runner_policy(45, 384 * 1024**2))
            self.assertEqual(candidate.compile_policy('OrdinaryModule', digest), candidate.runner_policy(300, 12 * candidate.linux_job.GIB))

    def test_all_six_exact_pending_policy_receipts(self):
        for name in candidate.LINUX_PENDING_SOURCE_PINS:
            fixture, build, plan, path, policy = self.policy_receipt(name, True)
            self.assertEqual(policy, candidate.runner_policy(45, candidate.linux_job.GIB))
            self.check_modules(fixture, build, plan)

    def test_forged_exact_pending_receipt_policies_refused(self):
        changes = [('rss_cap_bytes', 512 * 1024**2), ('rss_cap_bytes', 2 * candidate.linux_job.GIB),
                   ('timeout_seconds', 46), ('reserve_bytes', 6 * candidate.linux_job.GIB)]
        initial = self.base
        for index, (key, value) in enumerate(changes):
            self.base = initial / str(index)
            fixture, build, plan, path, policy = self.policy_receipt('AguaLFrontTypedStringQuery', True)
            policy[key] = value
            marker = candidate.ext.read(path)
            marker['resource_policy'] = policy
            put(path, marker)
            fixture.rehash_linked_receipt(path, lambda row: row.update(policy=policy))
            with self.assertRaisesRegex(RuntimeError, 'expected resource policy'):
                self.check_modules(fixture, build, plan)
        self.base = initial

if __name__ == '__main__':
    unittest.main(verbosity=2)
