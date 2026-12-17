"""Disposable receipt/object fixtures and read-only plans. No proof tools run."""
import argparse
import contextlib
import io
import json
import os
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

import rocq_incremental as inc
import rocq_diagnostic_archive as archive


def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, sort_keys=True))


def supervised_receipt(attempt, receipt, timed_out):
    """Extra metadata for tests that also check the offline reader."""
    receipt.update(schema=1, scope='command execution evidence only', started_utc='start')
    request = {k: v for k, v in receipt.items() if k not in ('outputs', 'evidence_files')}
    request.update(status='not_started', exit_code=None, failure=None)
    policy = receipt['policy']
    memory = dict(effective_headroom_bytes=policy['rss_cap_bytes'] + policy['reserve_bytes'],
                  cgroups=[dict(path='/', events=dict(oom=0, oom_kill=0))])
    leader = dict(pid=123, pgrp=123, start_ticks=876, rss_bytes=100, state='R')
    seconds = policy['timeout_seconds'] + 0.01 if timed_out else 0.01
    save(attempt / 'request.json', request)
    save(attempt / 'admission.json', memory)
    save(attempt / 'samples.jsonl', dict(elapsed_seconds=seconds, memory=memory, members=[leader]))
    if timed_out:
        (attempt / 'command.log').write_text('Chars 7086 - 7123 ...\n')
        del receipt['outputs']
        receipt.update(status='resource_stopped', exit_code=-15, failure='RuntimeError: wall time cap',
                       leader=leader, stop_action=[dict(pid=123, start_ticks=876, signal=15)],
                       elapsed_seconds=seconds + 0.05, finished_utc='finish',
                       minimum_headroom_bytes=memory['effective_headroom_bytes'], sampled_peak_group_rss_bytes=100)
    else:
        save(attempt / 'final-memory.json', memory)
    receipt['evidence_files'] = {p.name: inc.sha(p) for p in attempt.iterdir() if p.name != 'receipt.json'}


class IncrementalTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.prefix = self.root / 'prefix'; (self.prefix / 'bin').mkdir(parents=True)
        self.tools = {name: self.prefix / 'bin' / name for name in ('coqc', 'coqchk', 'coqdep', 'ocamlc')}
        for name, path in self.tools.items():
            path.write_text('non-executable test fixture ' + name)
        self.tool_hashes = {name: inc.sha(path) for name, path in self.tools.items()}
        self.libraries = {'fixture': 'no installed library is loaded'}
        self.runtime = inc.runtime_paths(self.prefix)
        self.origin = self.root / 'origin'; self.origin.mkdir()
        entries = {}
        for name, deps in (('A', []), ('B', ['A'])):
            (self.origin / (name + '.v')).write_text('source fixture ' + name)
            (self.origin / (name + '.vo')).write_text('object fixture ' + name)
            entries[name] = {'path': str(self.origin / (name + '.v')),
                             'sha256': inc.sha(self.origin / (name + '.v')), 'imports': deps}
        self.plan = {'order': ['A', 'B'], 'modules': entries, 'targets': ['B'], 'module_count': 2}
        save(self.origin / 'source-plan.json', self.plan)
        save(self.origin / 'identity.json', {'plan_sha256': inc.sha(self.origin / 'source-plan.json'),
             'tool_sha256': self.tool_hashes, 'library_sha256': self.libraries, 'runtime': self.runtime})
        for name, entry in entries.items():
            source, obj = self.origin / (name + '.v'), self.origin / (name + '.vo')
            inputs = [source] + [self.origin / (dep + '.vo') for dep in entry['imports']]
            receipt = self.origin / 'evidence' / name / 'receipt.json'
            self.make_receipt(receipt, [str(self.tools['coqc']), '-q', '-R', '.', 'ConLeche', name + '.v'],
                              self.origin, inputs, [obj], inc.fresh.runner_policy(300, 12 * inc.GIB), '')
            save(self.origin / 'compiled' / (name + '.json'), {'source_sha256': entry['sha256'],
                 'object_sha256': inc.sha(obj), 'receipt': str(receipt), 'receipt_sha256': inc.sha(receipt)})

    def make_receipt(self, path, command, cwd, inputs, outputs, policy, log):
        path.parent.mkdir(parents=True, exist_ok=True)
        (path.parent / 'command.log').write_text(log)
        value = {'status': 'command_passed_not_proof_accepted', 'exit_code': 0, 'failure': None,
                 'runner_sha256': inc.HELPERS[str(inc.CLOUD / 'linux_job.py')], 'command': command, 'cwd': str(cwd),
                 'executable': {'path': str(Path(command[0]).resolve()), 'sha256': inc.sha(command[0])},
                 'inputs': {str(p.resolve()): inc.sha(p) for p in inputs}, 'policy': policy,
                 'expected_outputs': [str(p.resolve()) for p in outputs],
                 'outputs': {str(p.resolve()): inc.sha(p) for p in outputs},
                 'evidence_files': {'command.log': inc.sha(path.parent / 'command.log')}, **inc.FLAGS}
        save(path, value)
        return value

    def origins(self, directory=None):
        return inc.Origins([directory or self.origin], self.tool_hashes, self.libraries, self.runtime)

    def test_repeated_origin_references_validate_each_expected_digest(self):
        origins = self.origins()
        obj = self.origin / 'A.vo'
        digest = inc.sha(obj)
        with patch.object(inc, 'sha', wraps=inc.sha) as compute:
            self.assertEqual(origins.hash(obj), digest)
            self.assertEqual(origins.hash(str(obj), digest), digest)
            with self.assertRaisesRegex(RuntimeError, 'changed origin input'):
                origins.hash(obj, '0' * 64)
            self.assertEqual(compute.call_count, 1)
        origins.recheck()
        obj.write_bytes(b'replaced')
        with self.assertRaisesRegex(RuntimeError, 'origin changed during use'):
            origins.recheck()

    def test_redirected_reference_rejected_even_with_same_content(self):
        origins = self.origins()
        alias, other = self.root / 'alias', self.root / 'other'
        other.mkdir()
        shutil.copyfile(self.origin / 'A.vo', other / 'A.vo')
        alias.symlink_to(self.origin, target_is_directory=True)
        self.assertEqual(origins.hash(alias / 'A.vo'), origins.hash(self.origin / 'A.vo'))
        origins.recheck()
        origins.release_for_kernel()
        alias.unlink()
        alias.symlink_to(other, target_is_directory=True)
        with self.assertRaisesRegex(RuntimeError, 'origin path changed during use'):
            origins.recheck()

    def test_release_preserves_every_file_check(self):
        origins = self.origins()
        origins.module(self.origin, 'B')
        hashes, spellings = origins.hashes.copy(), origins._resolved.copy()
        self.assertTrue(origins.documents and origins.contexts and origins.verified)
        origins.recheck()
        origins.release_for_kernel()
        self.assertFalse(origins.documents or origins.contexts or origins.verified)
        self.assertEqual((origins.hashes, origins._resolved), (hashes, spellings))
        with patch.object(inc, 'sha', wraps=inc.sha) as hashed:
            origins.recheck()
        self.assertCountEqual([c.args[0] for c in hashed.call_args_list], hashes.keys())
        (self.origin / 'evidence/B/command.log').write_text('changed')
        with self.assertRaisesRegex(RuntimeError, 'origin changed during use'):
            origins.recheck()

    @unittest.skipUnless(hasattr(os, 'posix_fadvise') and Path('/proc/self/fd').is_dir(), 'Linux')
    def test_origin_advice_only_on_regular_canonical_files(self):
        target = self.origin / 'A.vo'
        link = self.root / 'linked'
        link.symlink_to(target)
        before = target.read_bytes()
        with patch.object(inc.os, 'posix_fadvise', side_effect=OSError('unsupported')) as hint:
            for p in [self.origin, link, self.root / 'absent']:
                inc._advise_origin(p)
            hint.assert_not_called()
            inc._advise_origin(target)
            hint.assert_called_once()
            self.assertEqual(hint.call_args.args[1:], (0, 0, os.POSIX_FADV_DONTNEED))
            with self.assertRaises(OSError):
                os.fstat(hint.call_args.args[0])
        self.assertEqual(target.read_bytes(), before)

    def test_original_object_change_after_release_invalidates_build(self):
        release = inc.Origins.release_for_kernel
        def changed(origins):
            release(origins)
            (self.origin / 'A.vo').write_text('changed')
        log = 'CONTEXT SUMMARY\n' + ''.join('* ' + c + ' <none>\n' for c in inc.fresh.CATEGORIES)
        with patch.object(inc.Origins, 'release_for_kernel', changed):
            with self.assertRaisesRegex(RuntimeError, 'origin changed during use'):
                self.fixture_build(kernel_log=log)
        result = json.loads((self.root / 'build/result.json').read_text())
        self.assertEqual(result['status'], 'failed')
        self.assertFalse(result['recursive_kernel_checked'])

    def test_changed_metadata_between_hash_and_read_rejected(self):
        origins = self.origins()
        path = self.origin / 'compiled/A.json'
        origins.hash(path)
        save(path, {'substituted': True})
        with self.assertRaisesRegex(RuntimeError, 'metadata changed while reading'):
            origins.doc(path)
        self.assertNotIn(path, origins.documents)

    @unittest.skipUnless(hasattr(os, 'O_PATH') and Path('/proc/self/fd').is_dir(), 'Linux procfs')
    def test_direct_origin_path_and_fallback_close_fds(self):
        obj = str((self.origin / 'A.vo').resolve(strict=True))
        before = set(os.listdir('/proc/self/fd'))
        for _ in range(8):
            self.assertTrue(inc._direct_origin_path(obj))
        with patch.object(inc.os, 'readlink', side_effect=PermissionError('procfs unavailable')):
            self.assertFalse(inc._direct_origin_path(obj))
            origins = self.origins()
            self.assertIsNotNone(origins.module(self.origin, 'B'))
            origins.recheck()
        self.assertEqual(set(os.listdir('/proc/self/fd')), before)

    def test_origin_redirect_and_same_path_replacement(self):
        origins = self.origins()
        self.assertIsNotNone(origins.module(self.origin, 'B'))
        obj = self.origin / 'A.vo'
        copy = self.root / 'copy.vo'
        obj.rename(copy)
        obj.symlink_to(copy)
        with self.assertRaisesRegex(RuntimeError, 'origin path changed during use'):
            origins.recheck()
        obj.unlink()
        obj.write_bytes(b'different object under original spelling')
        with self.assertRaisesRegex(RuntimeError, 'origin changed during use'):
            origins.recheck()

    def test_lexical_dotdot_through_symlink_is_not_normalized_away(self):
        origins = self.origins()
        nested = self.origin / 'nested'
        nested.mkdir()
        link = self.root / 'link'
        link.symlink_to(nested, target_is_directory=True)
        spelling = str(link / '..' / 'A.vo')
        self.assertEqual(origins.hash(spelling), inc.sha(self.origin / 'A.vo'))
        self.assertFalse(inc._direct_origin_path(spelling))
        origins.recheck()
        other = self.root / 'other'
        (other / 'nested').mkdir(parents=True)
        shutil.copyfile(self.origin / 'A.vo', other / 'A.vo')
        link.unlink()
        link.symlink_to(other / 'nested', target_is_directory=True)
        with self.assertRaisesRegex(RuntimeError, 'origin path changed during use'):
            origins.recheck()

    def test_stale_descriptor_or_changed_command_log_fails_closed(self):
        obj = self.origin / 'A.vo'
        origins = self.origins()
        self.assertIsNotNone(origins.module(self.origin, 'B'))
        (self.origin / 'evidence/B/command.log').write_bytes(b'replaced compiler log')
        with self.assertRaisesRegex(RuntimeError, 'origin changed during use'):
            origins.recheck()
        with self.assertRaisesRegex(RuntimeError, 'changed origin input'):
            self.origins().module(self.origin, 'B')
        with obj.open('rb'):
            obj.unlink()
            self.assertFalse(inc._direct_origin_path(str(obj)))
            with self.assertRaises(FileNotFoundError):
                origins.recheck()

    def test_disappeared_file_rejected_even_after_recheck(self):
        origins = self.origins()
        obj = self.origin / 'A.vo'
        origins.hash(obj)
        origins.recheck()
        obj.unlink()
        with self.assertRaises(FileNotFoundError):
            origins.recheck()

    def test_changed_dependency_invalidates_unchanged_dependent(self):
        origins = self.origins(); entry = self.plan['modules']['B']
        self.assertIsNotNone(origins.select('B', entry, {'A': inc.sha(self.origin / 'A.vo')}))
        self.assertIsNone(origins.select('B', entry, {'A': '0' * 64}))
        self.assertIsNone(origins.select('B', dict(entry, imports=[]), {}))
        self.assertIsNone(origins.select('B', dict(entry, sha256='0' * 64), {'A': '0' * 64}))

    def test_failed_receipt_and_unmarked_output_are_not_reused(self):
        marker_path = self.origin / 'compiled/A.json'
        marker = json.loads(marker_path.read_text()); path = Path(marker['receipt'])
        receipt = json.loads(path.read_text()); receipt.update(status='failed', exit_code=1)
        save(path, receipt); marker['receipt_sha256'] = inc.sha(path); save(marker_path, marker)
        with self.assertRaisesRegex(RuntimeError, 'did not succeed'):
            self.origins().module(self.origin, 'A')
        marker_path.unlink()  # A stale .vo alone cannot become a reuse candidate.
        self.assertIsNone(self.origins().module(self.origin, 'A'))

    def test_corrupted_source_object_or_toolchain_rejected(self):
        original = (self.origin / 'A.vo').read_bytes()
        (self.origin / 'A.vo').write_bytes(b'changed object')
        with self.assertRaisesRegex(RuntimeError, 'changed origin input'):
            self.origins().module(self.origin, 'A')
        (self.origin / 'A.vo').write_bytes(original)
        with self.assertRaisesRegex(RuntimeError, 'toolchain/runtime differs'):
            inc.Origins([self.origin], self.tool_hashes, {'different': 'library'}, self.runtime)

    def test_partial_copy_follows_original_successful_compiler_receipt(self):
        copied = self.root / 'copied'; shutil.copytree(self.origin, copied)
        original = self.origin / 'compiled/B.json'; marker = json.loads(original.read_text())
        record = {'destination': str(copied / 'B.vo'), 'destination_sha256': marker['object_sha256'],
                  'module_source_sha256': marker['source_sha256'],
                  'original_compile_receipt': {k: marker[k] for k in ('receipt', 'receipt_sha256')},
                  'original_compile_marker': {'path': str(original), 'sha256': inc.sha(original)}}
        path = copied / 'copies/B.json'; save(path, record)
        save(copied / 'compiled/B.json', {'kind': 'reused_partial_certificate',
             'source_sha256': marker['source_sha256'], 'object_sha256': marker['object_sha256'],
             'copy_receipt': str(path), 'copy_receipt_sha256': inc.sha(path)})
        result = self.origins(copied).module(copied, 'B')
        self.assertEqual(result['original_compile_receipt'], record['original_compile_receipt'])
        self.assertEqual(result['dependencies'], {'A': inc.sha(self.origin / 'A.vo')})

    def test_module_count_and_pin_mismatches_rejected(self):
        pins = {n: e['sha256'] for n, e in self.plan['modules'].items()}
        inc.validate_plan(self.plan, pins)
        for bad in (1, True, 2.0):
            with self.subTest(count=bad), self.assertRaises(RuntimeError):
                inc.validate_plan(dict(self.plan, module_count=bad), pins)
        with self.assertRaises(RuntimeError):
            inc.validate_plan(self.plan, dict(pins, A='0' * 64))

    def fixture_build(self, change_a=False, tamper_copied_marker=False, origin_directory=None,
                      build_name='build', profile='main', kernel_log=None, library_scans=None,
                      keep_going=False, fail_a=None, mutate_timeout=None, short_trials=False):
        plan = json.loads(json.dumps(self.plan))
        if fail_a == 'timeout':
            plan.update(schema=1, **inc.FLAGS)
        if change_a:
            new = self.root / 'new-A.v'; new.write_text('changed source fixture A')
            plan['modules']['A'].update(path=str(new), sha256=inc.sha(new))
        plan_path, pins_path = self.root / 'plan.json', self.root / 'pins.json'
        save(plan_path, plan); save(pins_path, {n: e['sha256'] for n, e in plan['modules'].items()})
        args = argparse.Namespace(plan=plan_path, source_pins=pins_path, prefix=self.prefix,
            source_root=[self.root], build=self.root / build_name, profile=profile, compile_only=kernel_log is None,
            keep_going=keep_going, short_trials=short_trials)
        calls = []
        def job(_dependency_digest, command, cwd, evidence, inputs, outputs, seconds, rss, reserve):
            calls.append(command)
            name = Path(command[0]).name
            if name == 'coqchk':
                if kernel_log is None:
                    raise AssertionError('compile-only must not invoke the kernel')
                self.assertEqual(reserve, 7 * inc.GIB)
                log = kernel_log
            elif command[1:] == ['--version']:
                log = 'version 9.2.0 compiled with OCaml 5.4.1\n'
            elif command[1:] == ['-version']:
                log = '5.4.1\n'
            elif command[1:] == ['-where']:
                log = self.runtime['ROCQLIB'] + '\n'
            elif name == 'coqdep':
                if '-sort' in command:
                    log = ' '.join(n + '.v' for n in plan['order']) + '\n'
                else:
                    log = ''.join(f'{n}.vo: {n}.v' + ''.join(f' {d}.vo' for d in row['imports']) + '\n'
                                  for n, row in plan['modules'].items())
            elif fail_a and command[-1] == 'A.v':
                log = 'File "./A.v", line 42, characters 0-5:\nError: No primitive equality found.\n'
                if fail_a == 'no_location':
                    log = 'unexpected failure'
            else:
                log = ''
                for output in outputs:
                    output.write_text('fixture new object ' + output.stem)
            attempt = evidence / str(len(calls)); receipt_path = attempt / 'receipt.json'
            failed = fail_a and command[-1] == 'A.v'
            value = self.make_receipt(receipt_path, command, cwd, inputs, [] if failed else outputs,
                                      inc.fresh.runner_policy(seconds, rss), log)
            if failed:
                value.update(status='command_failed', exit_code=1, failure='RuntimeError: nonzero command exit',
                             expected_outputs=[str(outputs[0])])
                if fail_a == 'tampered':
                    inputs[0].write_text('changed')
                if fail_a == 'object':
                    outputs[0].write_text('partial object')
                if fail_a == 'resource_stopped':
                    value.update(status=fail_a, exit_code=-15)
                save(receipt_path, value)
            if fail_a == 'timeout':
                supervised_receipt(attempt, value, failed)
                if failed and mutate_timeout:
                    mutate_timeout(attempt, value)
                save(receipt_path, value)
            return attempt, value
        actual_save = inc.exclusive_json
        def saving(path, value):
            actual_save(path, value)
            if tamper_copied_marker and path.name == 'B.json':
                earlier = path.with_name('A.json')
                earlier.write_text(earlier.read_text() + ' ')
        with patch.object(inc.fresh, 'run_with_dependency_identity', side_effect=job), \
                patch.object(inc.fresh, 'libraries', return_value=self.libraries, side_effect=library_scans), \
                patch.object(inc, 'exclusive_json', side_effect=saving), contextlib.redirect_stdout(io.StringIO()):
            result = inc.run_build(args, self.tools, self.tool_hashes, self.libraries, self.runtime,
                                   self.origins(origin_directory))
        return result, calls

    def add_independent_branch(self):
        for name, imports in [('C', []), ('D', ['B', 'C'])]:
            source = self.root / (name + '.v')
            source.write_text('new source ' + name)
            self.plan['order'].append(name)
            self.plan['module_count'] += 1
            self.plan['modules'][name] = dict(path=str(source), sha256=inc.sha(source), imports=imports)
        self.plan['targets'] = ['D']

    def test_short_trials_require_timed_diagnostics(self):
        for args in ({}, dict(keep_going=True, kernel_log='no kernel')):
            with self.assertRaises(RuntimeError):
                self.fixture_build(short_trials=True, **args)
        self.assertFalse((self.root / 'build').exists())

    def test_short_trial_limit_is_bound_to_the_compile(self):
        result, calls = self.fixture_build(change_a=True, keep_going=True, short_trials=True)
        b = self.root / 'build'
        identity = json.loads((b / 'identity.json').read_bytes())
        self.assertEqual(identity['trial_seconds'], 45)
        self.assertEqual(identity['resource_contract'], inc.resource_contract('main'))
        self.assertFalse(result['recursive_kernel_checked'])
        self.assertNotIn('coqchk', [Path(c[0]).name for c in calls])
        receipts = [json.loads(Path(ref['receipt']).read_bytes()) for ref in result['commands']]
        self.assertEqual([r['policy']['timeout_seconds'] for r in receipts], [30, 30, 30, 120, 120, 45, 45])
        for rc in receipts[5:]:
            self.assertEqual(rc['policy'], inc.fresh.runner_policy(45, 12 * inc.GIB))
        retry, _ = self.fixture_build(change_a=True, origin_directory=b, build_name='default')
        self.assertEqual(retry['reused_modules'], ['A', 'B'])
        for changed in [dict(trial_seconds=46), dict(compile_only=False), dict(compiler_timing=False)]:
            with self.assertRaisesRegex(RuntimeError, 'invalid short trial'):
                inc.compile_policy(dict(identity, **changed), 'A', 'a' * 64)

    def test_short_trials_retain_source_specific_limits(self):
        identity = dict(trial_seconds=45, compile_only=True, keep_going=True, compiler_timing=True,
                        profile='agua', resource_contract=inc.resource_contract('agua'))
        pins = {**inc.fresh.LINUX_PENDING_SOURCE_PINS,
                inc.fresh.EXCEPTION['module']: inc.fresh.EXCEPTION['source_sha256']}
        for name, pin in [*pins.items(), ('Other', 'a' * 64)]:
            for digest in [pin, 'b' * 64]:
                with self.subTest(name=name, digest=digest):
                    expected = dict(inc.policies('agua', name, digest), timeout_seconds=45)
                    policy = inc.compile_policy(identity, name, digest)
                    self.assertEqual(policy, expected)
                    archive.check_trial_policy(identity, name, digest, policy)
                    for patch in (dict(timeout_seconds=45.0), dict(reserve_bytes=1), dict(rss_cap_bytes=1)):
                        with self.assertRaisesRegex(ValueError, 'short trial policy'):
                            archive.check_trial_policy(identity, name, digest, dict(policy, **patch))

    def test_short_trial_reuse_rejects_rehashed_policy_edit(self):
        self.fixture_build(change_a=True, keep_going=True, short_trials=True)
        b = self.root / 'build'
        mark = b / 'compiled/A.json'
        marker = json.loads(mark.read_bytes())
        rc = Path(marker['receipt'])
        data = json.loads(rc.read_bytes())
        data['policy']['timeout_seconds'] = 300
        save(rc, data)
        save(mark, dict(marker, receipt_sha256=inc.sha(rc)))
        with self.assertRaisesRegex(RuntimeError, 'resource policy'):
            self.origins(b).module(b, 'A')

    def test_short_timeout_still_fails_and_preserves_archive(self):
        self.add_independent_branch()
        with self.assertRaisesRegex(RuntimeError, '1 compiler timeouts, 0 source errors, 2 blocked modules'):
            self.fixture_build(change_a=True, keep_going=True, short_trials=True, fail_a='timeout')
        b = self.root / 'build'
        result = json.loads((b / 'result.json').read_bytes())
        self.assertEqual(result['compiled_modules'], ['C'])
        self.assertEqual(result['blocked_modules'], {'B': ['A'], 'D': ['B']})
        self.assertFalse((b / 'A.vo').exists())
        self.assertEqual(self.validate_diagnostic(b)['failed'], 1)
        rc = json.loads(Path(result['failed_modules']['A']['receipt']).read_bytes())
        self.assertEqual(rc['policy']['timeout_seconds'], 45)
        self.assertEqual(rc['status'], 'resource_stopped')

    def test_keep_going_times_new_compiles_and_reuses_their_receipts(self):
        result, calls = self.fixture_build(change_a=True, keep_going=True)
        b = self.root / 'build'
        self.assertTrue(json.loads((b / 'identity.json').read_bytes())['compiler_timing'])
        self.assertEqual([c[1:] for c in calls if c[-1] in ('A.v', 'B.v') and Path(c[0]).name == 'coqc'],
                         [['-q', '-time', '-R', '.', 'ConLeche', n + '.v'] for n in ('A', 'B')])
        retry, calls = self.fixture_build(change_a=True, origin_directory=b, build_name='retry')
        self.assertEqual(retry['reused_modules'], result['compiled_modules'])
        self.assertFalse(any('-time' in c for c in calls))
        # The compiler flags must still agree with the original identity.
        identity = json.loads((b / 'identity.json').read_bytes())
        identity.pop('compiler_timing')
        save(b / 'identity.json', identity)
        with self.assertRaisesRegex(RuntimeError, 'compiler command/tool differs'):
            self.origins(b).module(b, 'A')

    def test_timing_requires_diagnostic_identity_and_exact_arguments(self):
        coqc = self.tools['coqc']
        self.assertEqual(inc.compiler_command(coqc, 'A', {}),
                         [str(coqc), '-q', '-R', '.', 'ConLeche', 'A.v'])
        for timed, only, keep in [(1, True, True), (True, False, True), (True, True, False)]:
            with self.subTest(timed=timed, only=only, keep=keep), self.assertRaisesRegex(
                    RuntimeError, 'compiler timing mode'):
                inc.compiler_command(coqc, 'A', dict(compiler_timing=timed, compile_only=only, keep_going=keep))
        path = self.origin / 'evidence/A/receipt.json'
        receipt = json.loads(path.read_bytes())
        receipt['command'].insert(2, '-time')
        save(path, receipt)
        mark = self.origin / 'compiled/A.json'
        save(mark, dict(json.loads(mark.read_bytes()), receipt_sha256=inc.sha(path)))
        with self.assertRaisesRegex(RuntimeError, 'compiler command/tool differs'):
            self.origins().module(self.origin, 'A')

    def test_timing_receipt_must_include_controls(self):
        self.fixture_build(change_a=True, keep_going=True)
        b = self.root / 'build'
        mark = b / 'compiled/A.json'
        marker = json.loads(mark.read_bytes())
        receipt = Path(marker['receipt'])
        value = json.loads(receipt.read_bytes())
        for control in ('identity.json', 'source-plan.json', 'source-pins.json', 'controls/rocq_incremental.py'):
            with self.subTest(control=control):
                inputs = value['inputs'].copy()
                del inputs[str(b / control)]
                save(receipt, dict(value, inputs=inputs))
                save(mark, dict(marker, receipt_sha256=inc.sha(receipt)))
                with self.assertRaisesRegex(RuntimeError, 'compiler controls absent or changed'):
                    self.origins(b).module(b, 'A')

    def test_keep_going_runs_only_independent_work_and_still_fails(self):
        self.add_independent_branch()
        with self.assertRaisesRegex(RuntimeError, '1 source errors, 2 blocked modules'):
            self.fixture_build(change_a=True, keep_going=True, fail_a='source')
        b = self.root / 'build'
        result = json.loads((b / 'result.json').read_bytes())
        self.assertEqual(result['status'], 'failed')
        self.assertEqual(result['failed_modules'], {'A': result['commands'][-2]})
        self.assertEqual(result['blocked_modules'], {'B': ['A'], 'D': ['B']})
        self.assertEqual(result['compiled_modules'], ['C'])
        self.assertFalse(result['recursive_kernel_checked'] or result['proof_acceptance'] or result['full_port_complete'])
        self.assertEqual(list((b / 'compiled').iterdir()), [b / 'compiled/C.json'])
        retry, _ = self.fixture_build(change_a=True, origin_directory=b, build_name='retry')
        self.assertEqual(retry['reused_modules'], ['C'])
        self.assertEqual(retry['compiled_modules'], ['A', 'B', 'D'])

    def test_keep_going_rejects_kernel_and_default_stops_on_source_error(self):
        self.add_independent_branch()
        with self.assertRaisesRegex(RuntimeError, 'requires --compile-only'):
            self.fixture_build(keep_going=True, kernel_log='no kernel')
        with self.assertRaisesRegex(RuntimeError, 'command failed'):
            self.fixture_build(change_a=True, fail_a='source')
        self.assertFalse((self.root / 'build/C.vo').exists())

    def validate_diagnostic(self, build):
        # Exercise only the in-memory verifier. Objects remain separate.
        tree, objects = {}, {}
        for path in build.rglob('*'):
            if path.suffix == '.vo':
                objects[path.name] = inc.sha(path)
            elif path.is_file():
                tree[str(path.relative_to(build))] = archive.Entry(0o444, 1, path.read_bytes())
        return archive.validate(build.name, tree, objects)

    def test_keep_going_timeout_blocks_only_dependents_and_preserves_evidence(self):
        self.add_independent_branch()
        with self.assertRaisesRegex(RuntimeError, '1 compiler timeouts, 0 source errors, 2 blocked modules'):
            self.fixture_build(change_a=True, keep_going=True, fail_a='timeout')
        b = self.root / 'build'
        result = json.loads((b / 'result.json').read_bytes())
        self.assertEqual(result['status'], 'failed')
        self.assertEqual(result['failed_modules'], {'A': result['commands'][-2]})
        self.assertEqual(result['blocked_modules'], {'B': ['A'], 'D': ['B']})
        self.assertFalse(any(result[k] for k in ('recursive_kernel_checked', 'partial_certificate_issued', *inc.FLAGS)))
        self.assertEqual(result['compiled_modules'], ['C'])
        self.assertEqual(list(b.glob('*.vo')), [b / 'C.vo'])
        self.assertEqual(list((b / 'compiled').iterdir()), [b / 'compiled/C.json'])
        summary = self.validate_diagnostic(b)
        self.assertEqual((summary['failed'], summary['blocked'], summary['resource_stop']), (1, 2, None))
        retry, _ = self.fixture_build(change_a=True, origin_directory=b, build_name='retry')
        self.assertEqual(retry['reused_modules'], ['C'])
        self.assertEqual(retry['compiled_modules'], ['A', 'B', 'D'])

        # Even rehashing the modified receipt and updating both references
        # cannot turn a different supervised stop into a continued timeout.
        path = Path(result['failed_modules']['A']['receipt'])
        rc = json.loads(path.read_bytes())
        self.assertEqual(rc['status'], 'resource_stopped')
        for mutation in [dict(stop_action=[]), dict(failure='RuntimeError: live memory reserve')]:
            save(path, {**rc, **mutation})
            for ref in [result['commands'][-2], result['failed_modules']['A']]:
                ref['receipt_sha256'] = inc.sha(path)
            save(b / 'result.json', result)
            with self.assertRaisesRegex(ValueError, 'unsafe compiler timeout'):
                self.validate_diagnostic(b)

    def test_default_timeout_is_terminal_and_legacy_archive_still_validates(self):
        self.add_independent_branch()
        with self.assertRaisesRegex(RuntimeError, 'command failed'):
            self.fixture_build(change_a=True, fail_a='timeout')
        b = self.root / 'build'
        self.assertFalse((b / 'C.vo').exists())
        summary = self.validate_diagnostic(b)
        self.assertEqual((summary['failed'], summary['resource_stop']), (0, 'A'))

    def test_timeout_rechecks_evidence_before_final_accounting(self):
        self.add_independent_branch()
        def late_change(*args):
            log = self.root / 'build/evidence/6/command.log'
            log.write_text('altered after continuation')
            return self.libraries
        with self.assertRaisesRegex(RuntimeError, 'compiler diagnostic changed'):
            self.fixture_build(change_a=True, keep_going=True, fail_a='timeout', library_scans=late_change)
        self.assertTrue((self.root / 'build/C.vo').exists())

    def test_keep_going_rejects_ambiguous_timeout_or_partial_output(self):
        self.add_independent_branch()
        def change_sample(mutate):
            def edit(attempt, rc):
                path = attempt / 'samples.jsonl'
                sample = json.loads(path.read_bytes())
                mutate(sample)
                save(path, sample)
                rc['evidence_files'][path.name] = inc.sha(path)
            return edit
        mutations = {
            'rss': lambda p,r: r.update(failure='RuntimeError: process-group RSS cap'),
            'reserve': change_sample(lambda s: s['memory'].update(effective_headroom_bytes=1)),
            'oom': change_sample(lambda s: s['memory']['cgroups'][0]['events'].update(oom=1)),
            'over': change_sample(lambda s: s['members'][0].update(rss_bytes=100*inc.GIB)),
            'early': change_sample(lambda s: s.update(elapsed_seconds=1)),
            'identity': lambda p,r: r['stop_action'][0].update(start_ticks=875),
            'emergency': lambda p,r: r.update(emergency_stop=[]),
            'exit': lambda p,r: r.update(exit_code=-9),
            'log': lambda p,r: (p/'command.log').write_text('changed'),
            'samples': lambda p,r: r['evidence_files'].pop('samples.jsonl'),
            'request': lambda p,r: r.update(started_utc='different'),
            'policy': lambda p,r: r['policy'].update(timeout_seconds=299),
            'source': lambda p,r: (p.parents[1]/'A.v').write_text('changed'),
            'object': lambda p,r: (p.parents[1]/'A.vo').write_text('partial'),
            'symlink': lambda p,r: (p.parents[1]/'A.vo').symlink_to('missing'),
            'marker': lambda p,r: save(p.parents[1]/'compiled/A.json', {}),
        }
        for name, mutate in mutations.items():
            with self.subTest(name=name):
                with self.assertRaises(RuntimeError):
                    self.fixture_build(change_a=True, fail_a='timeout', keep_going=True,
                                       build_name=name, mutate_timeout=mutate)
                self.assertFalse((self.root / name / 'C.vo').exists())
                self.assertFalse(json.loads((self.root / name / 'result.json').read_bytes())['failed_modules'])

    def test_keep_going_halts_on_unknown_failure_or_bad_evidence(self):
        self.add_independent_branch()
        for kind, message in [('resource_stopped', 'command failed'), ('tampered', 'inputs or executable'),
                              ('no_location', 'missing source diagnostic'), ('object', 'unexpected output')]:
            with self.subTest(kind=kind):
                with self.assertRaisesRegex(RuntimeError, message):
                    self.fixture_build(change_a=True, keep_going=True, fail_a=kind, build_name=kind)
                self.assertFalse((self.root / kind / 'C.vo').exists())

    def add_elf_target(self):
        name = 'AguaLELFChecker'
        source = self.root / (name + '.v')
        source.write_text('fixture for the single ELF target')
        self.plan['order'].append(name)
        self.plan['module_count'] += 1
        self.plan['modules'][name] = {'path': str(source), 'sha256': inc.sha(source), 'imports': ['B']}
        self.plan['targets'] = [name]

    def test_elf_profile_is_limited_to_one_target(self):
        with self.assertRaisesRegex(RuntimeError, 'AguaLELFChecker'):
            self.fixture_build(profile='agua-elf')
        self.add_elf_target()
        self.plan['targets'].append('B')
        with self.assertRaisesRegex(RuntimeError, 'AguaLELFChecker'):
            self.fixture_build(profile='agua-elf')
        self.assertFalse((self.root / 'build').exists())

    def test_elf_profile_preserves_compiler_limits_and_existing_profiles(self):
        self.assertEqual(inc.policies('agua'), inc.fresh.runner_policy(3600, 4 * inc.GIB))
        self.assertEqual(inc.policies('main'), inc.fresh.runner_policy(3600, 16 * inc.GIB))
        self.assertEqual(inc.policies('main', 'A', '0' * 64), inc.fresh.runner_policy(300, 12 * inc.GIB))
        exception = inc.fresh.EXCEPTION
        cases = [('A', '0' * 64), (exception['module'], exception['source_sha256']),
                 (exception['module'], '0' * 64), *inc.fresh.LINUX_PENDING_SOURCE_PINS.items()]
        for name, digest in cases:
            with self.subTest(module=name, digest=digest):
                self.assertEqual(inc.policies('agua-elf', name, digest), inc.policies('agua', name, digest))
                self.assertEqual(inc.policies('agua-verdict', name, digest), inc.policies('agua', name, digest))

    def test_elf_kernel_receipt_and_identity_agree(self):
        self.add_elf_target()
        log = 'CONTEXT SUMMARY\n' + ''.join('* ' + c + ' <none>\n' for c in inc.fresh.CATEGORIES)
        baseline = inc.fresh.resource_contract()
        result, calls = self.fixture_build(profile='agua-elf', kernel_log=log)
        self.assertEqual(result['reused_modules'], ['A', 'B'])
        self.assertEqual(result['compiled_modules'], ['AguaLELFChecker'])
        self.assertTrue(result['recursive_kernel_checked'])
        self.assertFalse(result['proof_acceptance'] or result['full_port_complete'])
        self.assertEqual(calls[-1], [str(self.tools['coqchk']), '-silent', '-o', '-R', '.', 'ConLeche',
                                     'ConLeche.AguaLELFChecker'])
        identity = json.loads((self.root / 'build/identity.json').read_text())
        self.assertEqual(identity['profile'], 'agua-elf')
        expected = inc.fresh.runner_policy(10800, 8 * inc.GIB)
        contract = identity['resource_contract']
        self.assertEqual(contract['kernel'], expected)
        self.assertEqual(contract['compile']['recursive_kernel_policy'], expected)
        self.assertEqual(contract['compile']['fixed_arguments'],
                         dict(baseline['fixed_arguments'], audit_seconds=10800, audit_rss_gib=8))
        receipt = json.loads(Path(result['kernel_receipt']['receipt']).read_text())
        self.assertEqual(receipt['policy'], expected)
        self.assertEqual(inc.fresh.resource_contract(), baseline)

    def test_elf_profile_still_rejects_unsafe_summary(self):
        self.add_elf_target()
        with self.assertRaisesRegex(RuntimeError, 'assumption category'):
            self.fixture_build(profile='agua-elf', kernel_log='CONTEXT SUMMARY\n* Axioms: unsafe\n')
        result = json.loads((self.root / 'build/result.json').read_text())
        self.assertEqual(result['status'], 'failed')
        self.assertFalse(result['recursive_kernel_checked'])

    def test_reviewed_elf_closure_with_real_plans(self):
        def read(name):
            directory = inc.CLOUD / 'evidence' / name
            plan = json.loads((directory / 'plan.json').read_bytes())
            pins = json.loads((directory / 'pins.json').read_bytes())
            _, entries, targets = inc.validate_plan(plan, pins)
            return entries, targets
        elf, _ = read('agua-loaded-elf-driver-v7')
        self.assertEqual(len(elf), 1333)
        self.assertEqual(inc.elf_closure_digest(elf), inc.ELF_CLOSURE_SHA256)
        entries, targets = read('agua-pending-verdict-v2')
        self.assertEqual(inc.closure(entries, ['AguaLELFChecker']), set(elf))
        inc.validate_profile('agua-verdict', entries, targets)
        # A new source pin outside the ELF closure is allowed after validate_plan.
        entries['AguaLNoVerdict']['sha256'] = '0' * 64
        inc.validate_profile('agua-verdict', entries, targets[::-1])
        for invalid in (targets[:-1], targets + ['AguaLELFChecker']):
            with self.assertRaisesRegex(RuntimeError, 'seven verdict targets'):
                inc.validate_profile('agua-verdict', entries, invalid)
        for name, change, message in (
                ('AguaLELFVerdict', {'imports': []}, 'must require AguaLELFChecker'),
                ('AguaLELFChecker', {'imports': []}, 'ELF dependency closure'),
                ('X64', {'sha256': '0' * 64}, 'ELF dependency closure')):
            with self.subTest(name=name, change=change), self.assertRaisesRegex(RuntimeError, message):
                inc.validate_profile('agua-verdict', {**entries, name: {**entries[name], **change}}, targets)
        for plan in ('agua-source-pending-v1', 'agua-elf-installation-v2'):
            with self.assertRaisesRegex(RuntimeError, 'seven verdict targets'):
                inc.validate_profile('agua-verdict', *read(plan))

    def test_linked_return_audit_matches_compiled_revision(self):
        from rocq_plan_delta import unpack
        evidence = inc.CLOUD / 'evidence'
        base = (evidence / 'agua-elf-print-request-v1/plan.json').read_bytes()
        change = json.loads((evidence / 'agua-elf-return-trace-v1/delta.json').read_bytes())
        plan, pins = unpack(base, change)
        order, entries, targets = inc.validate_plan(json.loads(plan), json.loads(pins))
        self.assertEqual(len(order), 2062)
        inc.validate_profile('agua-return', entries, targets)
        previous = json.loads((evidence / 'agua-pending-verdict-v10/plan.json').read_bytes())
        self.assertEqual({n: entries[n] for n in previous['order']}, previous['modules'])
        self.assertEqual(inc.closure(entries, previous['targets']), set(previous['order']))
        self.assertEqual(inc.elf_closure_digest(entries), inc.ELF_CLOSURE_SHA256)
        for bad in [targets[:-1], targets + ['AguaLELFVerdict'], previous['targets']]:
            with self.assertRaisesRegex(RuntimeError, 'ten return targets'):
                inc.validate_profile('agua-return', entries, bad)
        for name, delta in [('AguaLELFReturnTrace', {'imports': []}), ('AguaLELFMainReturn', {'imports': []}),
                            ('X64OutputService', {'sha256': '0' * 64}),
                            ('AguaLELFChecker', {'sha256': '0' * 64})]:
            with self.subTest(name=name), self.assertRaisesRegex(RuntimeError, 'return dependency'):
                inc.validate_profile('agua-return', {**entries, name: {**entries[name], **delta}}, targets)

    def test_return_single_recursive_command_and_resource_policy(self):
        log = 'CONTEXT SUMMARY\n' + ''.join('* ' + c + ' <none>\n' for c in inc.fresh.CATEGORIES)
        for name in sorted(inc.RETURN_TARGETS):
            source = self.root / (name + '.v')
            source.write_text('fixture ' + name)
            self.plan['order'].append(name)
            self.plan['module_count'] += 1
            self.plan['modules'][name] = dict(path=str(source), sha256=inc.sha(source), imports=['B'])
        self.plan['targets'] = sorted(inc.RETURN_TARGETS)
        digest = inc.closure_digest(self.plan['modules'], self.plan['targets'])
        with patch.object(inc, 'RETURN_CLOSURE_SHA256', digest):
            result, calls = self.fixture_build(profile='agua-return', kernel_log=log)
        commands = [c for c in calls if c[0] == str(self.tools['coqchk'])]
        self.assertEqual(commands, [[str(self.tools['coqchk']), '-o', '-R', '.', 'ConLeche',
                                    *['ConLeche.' + name for name in self.plan['targets']]]])
        self.assertTrue(result['recursive_kernel_checked'])
        self.assertFalse(result['proof_acceptance'] or result['full_port_complete'])
        receipt = json.loads(Path(result['kernel_receipt']['receipt']).read_bytes())
        kernel = inc.policies('agua-verdict')
        self.assertEqual(receipt['policy'], kernel)
        self.assertEqual(inc.resource_contract('agua-return')['compile']['recursive_kernel_policy'], kernel)
        source_hash = self.plan['modules']['B']['sha256']
        self.assertEqual(inc.policies('agua-return', 'B', source_hash), inc.policies('agua', 'B', source_hash))

    def test_joint_queue_profile_pins_sources_imports_and_targets(self):
        from rocq_plan_delta import unpack
        evidence = inc.CLOUD / 'evidence'

        def selection(base, revision):
            raw, pins = unpack((evidence / base / 'plan.json').read_bytes(),
                               json.loads((evidence / revision / 'delta.json').read_bytes()))
            return inc.validate_plan(json.loads(raw), json.loads(pins))

        left, linked, first = selection('agua-elf-request-rows-v1', 'agua-elf-linked-queue-v3')
        right, mixed, second = selection('agua-elf-print-request-v1', 'agua-guards-and-map-v4')
        self.assertEqual((len(left), len(right)), (5511, 3200))
        shared = linked.keys() & mixed.keys()
        self.assertEqual(len(shared), 3176)
        self.assertTrue(all(linked[n] == mixed[n] for n in shared))
        self.assertEqual(second[:37], first[:37])
        self.assertEqual(second[41:], ['AguaLPendingGuardReachable', 'AguaLPendingGuardWrites',
                                      'AguaLPendingGuardGraphs', 'AguaLPendingGuardIntegration',
                                      'X64MainMapReturn'])
        entries = linked | mixed
        targets = list(dict.fromkeys(first + second))
        self.assertEqual(tuple(targets), inc.LINKED_TARGETS)
        self.assertEqual(sum(len(row['imports']) for row in entries.values()), 70743)
        self.assertEqual((len(entries), len(targets)), (5535, 48))
        self.assertEqual(inc.closure(entries, targets), set(entries))
        self.assertEqual(inc.elf_closure_digest(entries), inc.ELF_CLOSURE_SHA256)
        self.assertEqual(inc.closure_digest(entries, inc.RETURN_TARGETS), inc.RETURN_CLOSURE_SHA256)
        inc.validate_profile('agua-linked', entries, targets)
        for bad in (first, second, targets[:-1], targets + targets[:1], targets[::-1]):
            with self.assertRaisesRegex(RuntimeError, 'linked targets'):
                inc.validate_profile('agua-linked', entries, bad)
        for name, change in (
                ('AguaLELFChecker', {'sha256': '0' * 64}),
                ('AguaLELFQueuedRows', {'imports': []}),
                ('AguaLPendingGuardReachable', {'sha256': '0' * 64}),
                ('AguaLPendingGuardWrites', {'imports': []}),
                ('AguaLPendingGuardGraphs', {'sha256': '0' * 64}),
                ('AguaLPendingGuardIntegration', {'imports': []}),
                ('AguaLPendingGuardSound', {'sha256': '0' * 64}),
                ('AguaLPendingGuardFrame', {'imports': []}),
                ('X64MainMapReturn', {'sha256': '0' * 64}),
                ('X64MainMapGuard', {'imports': []}),
                ('AguaLPendingCoreCalls', {'sha256': '0' * 64}),
                ('AguaLPendingReadbackGrowth', {'imports': []})):
            changed = {**entries, name: {**entries[name], **change}}
            with self.subTest(name=name), self.assertRaisesRegex(RuntimeError, 'linked dependency'):
                inc.validate_profile('agua-linked', changed, targets)

    def test_joint_queue_preserves_resource_guards_and_traced_command(self):
        kernel = inc.fresh.runner_policy(21600, 14 * inc.GIB)
        self.assertEqual(inc.policies('agua-linked'), kernel)
        self.assertEqual(kernel['reserve_bytes'], 7 * inc.GIB)
        self.assertEqual(kernel['sampling_seconds'], 0.1)
        self.assertEqual(inc.policies('agua-return'), inc.fresh.runner_policy(14400, 10 * inc.GIB))
        self.assertEqual(inc.policies('agua-verdict'), inc.policies('agua-return'))
        for name, digest in [('B', self.plan['modules']['B']['sha256']),
                             *inc.fresh.LINUX_PENDING_SOURCE_PINS.items()]:
            self.assertEqual(inc.policies('agua-linked', name, digest), inc.policies('agua', name, digest))
        log = 'CONTEXT SUMMARY\n' + ''.join('* ' + c + ' <none>\n' for c in inc.fresh.CATEGORIES)
        digest = inc.closure_digest(self.plan['modules'], self.plan['targets'])
        with patch.object(inc, 'LINKED_TARGETS', ('B',)), patch.object(inc, 'LINKED_CLOSURE_SHA256', digest):
            result, calls = self.fixture_build(profile='agua-linked', kernel_log=log)
            with self.assertRaisesRegex(RuntimeError, 'assumption category'):
                self.fixture_build(profile='agua-linked', build_name='unsafe',
                                   kernel_log='CONTEXT SUMMARY\n* Axioms: unsafe\n')
        commands = [c for c in calls if c[0] == str(self.tools['coqchk'])]
        self.assertEqual(commands, [[str(self.tools['coqchk']), '-o', '-R', '.', 'ConLeche', 'ConLeche.B']])
        self.assertTrue(result['recursive_kernel_checked'])
        self.assertFalse(result['proof_acceptance'] or result['full_port_complete'])
        self.assertFalse(json.loads((self.root / 'unsafe/result.json').read_bytes())['recursive_kernel_checked'])
        receipt = json.loads(Path(result['kernel_receipt']['receipt']).read_bytes())
        self.assertEqual(receipt['policy'], kernel)
        contract = json.loads((self.root / 'build/identity.json').read_bytes())['resource_contract']
        self.assertEqual(contract['kernel'], kernel)
        self.assertEqual(contract['compile']['recursive_kernel_policy'], kernel)
        self.assertEqual(contract['compile']['fixed_arguments']['audit_seconds'], 21600)
        self.assertEqual(contract['compile']['fixed_arguments']['audit_rss_gib'], 14)

    def test_ordered_worker_audit_has_exact_joint_closure(self):
        from rocq_plan_delta import unpack
        evidence = inc.CLOUD / 'evidence'
        base = (evidence / 'agua-elf-request-rows-v1/plan.json').read_bytes()

        def selection(revision):
            raw, pins = unpack(base, json.loads((evidence / revision / 'delta.json').read_bytes()))
            return inc.validate_plan(json.loads(raw), json.loads(pins))

        _, workers, first = selection('agua-ordered-workers-v3')
        _, linked, second = selection('agua-linked-audit-v1')
        _, read, _ = selection('x64-main-read-local-v4')
        order, entries, targets = selection('agua-ordered-audit-v1')
        self.assertEqual((len(workers), len(linked), len(workers.keys() & linked.keys())), (5982, 5535, 5515))
        self.assertEqual((len(order), len(targets), sum(len(v['imports']) for v in entries.values())),
                         (6002, 57, 77164))
        self.assertEqual(entries, linked | workers)
        self.assertEqual(entries, workers | linked)
        self.assertEqual({n: entries[n] for n in read}, read)
        self.assertEqual(targets, first + second)
        self.assertEqual(inc.closure_digest(entries, second), inc.LINKED_CLOSURE_SHA256)
        self.assertEqual(inc.elf_closure_digest(entries), inc.ELF_CLOSURE_SHA256)
        inc.validate_profile('agua-ordered', entries, targets)
        for bad in (first, second, targets[:-1], targets + targets[:1], targets[::-1]):
            with self.assertRaisesRegex(RuntimeError, 'ordered targets'):
                inc.validate_profile('agua-ordered', entries, bad)
        for name, change in [('AguaLELFOrderedCheck', {'imports': []}),
                             ('AguaLPendingBlockRecord', {'sha256': '0' * 64}),
                             ('X64MainReadEOF', {'imports': []}),
                             ('AguaLELFMainReturn', {'sha256': '0' * 64}),
                             ('AguaLELFChecker', {'sha256': '0' * 64})]:
            changed = {**entries, name: {**entries[name], **change}}
            with self.subTest(name=name), self.assertRaisesRegex(RuntimeError, 'ordered dependency'):
                inc.validate_profile('agua-ordered', changed, targets)

    def test_ordered_worker_checks_retain_full_kernel_guards(self):
        self.assertEqual(inc.policies('agua-ordered'), inc.policies('agua-linked'))
        self.assertEqual(inc.policies('agua-ordered', 'B', '0' * 64), inc.policies('agua', 'B', '0' * 64))
        digest = inc.closure_digest(self.plan['modules'], self.plan['targets'])
        log = 'CONTEXT SUMMARY\n' + ''.join('* ' + c + ' <none>\n' for c in inc.fresh.CATEGORIES)
        with patch.object(inc, 'ORDERED_TARGETS', ('B',)), patch.object(inc, 'ORDERED_CLOSURE_SHA256', digest):
            result, calls = self.fixture_build(profile='agua-ordered', kernel_log=log)
            with self.assertRaisesRegex(RuntimeError, 'assumption category'):
                self.fixture_build(profile='agua-ordered', build_name='unsafe',
                                   kernel_log='CONTEXT SUMMARY\n* Axioms: unsafe\n')
        commands = [c for c in calls if c[0] == str(self.tools['coqchk'])]
        self.assertEqual(commands, [[str(self.tools['coqchk']), '-o', '-R', '.', 'ConLeche', 'ConLeche.B']])
        self.assertTrue(result['recursive_kernel_checked'])
        self.assertFalse(result['proof_acceptance'] or result['full_port_complete'])
        self.assertFalse(json.loads((self.root / 'unsafe/result.json').read_bytes())['recursive_kernel_checked'])
        self.assertEqual(inc.resource_contract('agua-ordered')['compile']['recursive_kernel_policy'],
                         inc.fresh.runner_policy(21600, 14 * inc.GIB))

    def test_combined_selection_is_pinned(self):
        from rocq_plan_delta import unpack
        evidence = inc.CLOUD / 'evidence'
        base = (evidence / 'agua-elf-request-rows-v1/plan.json').read_bytes()

        def selection(name):
            raw, pins = unpack(base, json.loads((evidence / name / 'delta.json').read_bytes()))
            return inc.validate_plan(json.loads(raw), json.loads(pins))

        _, ordered, prefix = selection('agua-ordered-audit-v1')
        _, startup, _ = selection('agua-loaded-startup-v12')
        _, read, _ = selection('x64-main-read-local-v4')
        _, previous, roots = selection('agua-open-startup-all-v1')
        order, entries, targets = selection('agua-open-combined-v2')
        self.assertEqual((len(order), len(targets), sum(len(v['imports']) for v in entries.values())),
                         (6204, 71, 81157))
        self.assertEqual(targets[:57], prefix)
        self.assertEqual(tuple(targets), inc.COMBINED_TARGETS)
        self.assertEqual(targets[:68], roots)
        self.assertEqual(targets[68:], ['AguaLPendingPinSeven', 'AguaLPendingSliceDirect',
                                        'AguaLELFBufferedTrace'])
        self.assertLessEqual(previous.keys(), entries.keys())
        self.assertEqual(entries.keys() - previous.keys(),
                         {'AguaLPendingPinAnon', 'AguaLPendingPinSeven', 'AguaLPendingSliceCursor',
                          'AguaLPendingSliceDirect', 'AguaLELFBufferedTrace'})
        self.assertEqual(sum(entries[n] != v for n, v in previous.items()), 0)
        self.assertEqual(inc.closure_digest(previous, roots),
                         '95439615111e1cdbfb61e7ea33255d204d7ca4153903aed68ac025230a24ff48')
        self.assertLessEqual(startup.keys() | ordered.keys(), entries.keys())
        self.assertEqual(len(entries.keys() - ordered.keys()), 202)
        self.assertEqual(sum(entries[n] != v for n, v in ordered.items()), 53)
        self.assertEqual({n: entries[n] for n in read}, read)
        self.assertEqual(inc.closure_digest(entries, inc.RETURN_TARGETS), inc.RETURN_CLOSURE_SHA256)
        self.assertEqual(inc.elf_closure_digest(entries), inc.ELF_CLOSURE_SHA256)
        inc.validate_profile('agua-open-combined', entries, targets)
        for bad in (prefix, roots, targets[:-1], targets + targets[:1], targets[::-1],
                    targets[:57] + targets[57:][::-1], targets[:68] + targets[68:][::-1]):
            with self.assertRaisesRegex(RuntimeError, 'combined targets'):
                inc.validate_profile('agua-open-combined', entries, bad)
        for name, change in [('AguaLELFBufferedTrace', {'imports': []}),
                             ('AguaLPendingPinSeven', {'sha256': '0' * 64}),
                             ('AguaLPendingPinAnon', {'imports': []}),
                             ('AguaLPendingSliceDirect', {'imports': []}),
                             ('AguaLPendingSliceCursor', {'sha256': '0' * 64}),
                             ('AguaLELFBufferedSource', {'imports': []}),
                             ('AguaLPendingGraphTargets', {'sha256': '0' * 64}),
                             ('AguaLPendingReadbackGrowth', {'imports': []}),
                             ('AguaLPendingSliceOwners', {'sha256': '0' * 64}),
                             ('AguaLPendingPinNamesLevels', {'imports': []}),
                             ('AguaLELFOrderedCheck', {'sha256': ordered['AguaLELFOrderedCheck']['sha256']}),
                             ('X64MainReadEOF', {'imports': []}),
                             ('AguaLELFChecker', {'sha256': '0' * 64})]:
            changed = {**entries, name: {**entries[name], **change}}
            with self.subTest(name=name), self.assertRaisesRegex(RuntimeError, 'combined dependency'):
                inc.validate_profile('agua-open-combined', changed, targets)

    def test_combined_checks_retain_full_kernel_guards(self):
        kernel = inc.fresh.runner_policy(21600, 14 * inc.GIB)
        self.assertEqual(inc.policies('agua-open-combined'), inc.policies('agua-ordered'))
        self.assertEqual(inc.policies('agua-open-combined', 'B', '0' * 64), inc.policies('agua', 'B', '0' * 64))
        self.assertEqual(kernel['reserve_bytes'], 7 * inc.GIB)
        self.assertEqual(kernel['sampling_seconds'], 0.1)
        digest = inc.closure_digest(self.plan['modules'], self.plan['targets'])
        log = 'CONTEXT SUMMARY\n' + ''.join('* ' + c + ' <none>\n' for c in inc.fresh.CATEGORIES)
        with patch.object(inc, 'COMBINED_TARGETS', ('B',)), patch.object(inc, 'COMBINED_CLOSURE_SHA256', digest):
            result, calls = self.fixture_build(profile='agua-open-combined', kernel_log=log)
            with self.assertRaisesRegex(RuntimeError, 'assumption category'):
                self.fixture_build(profile='agua-open-combined', build_name='unsafe',
                                   kernel_log='CONTEXT SUMMARY\n* Axioms: unsafe\n')
        commands = [c for c in calls if c[0] == str(self.tools['coqchk'])]
        self.assertEqual(commands, [[str(self.tools['coqchk']), '-o', '-R', '.', 'ConLeche', 'ConLeche.B']])
        self.assertTrue(result['recursive_kernel_checked'])
        self.assertFalse(result['proof_acceptance'] or result['full_port_complete'])
        self.assertFalse(json.loads((self.root / 'unsafe/result.json').read_bytes())['recursive_kernel_checked'])
        self.assertEqual(json.loads(Path(result['kernel_receipt']['receipt']).read_bytes())['policy'], kernel)
        contract = json.loads((self.root / 'build/identity.json').read_bytes())['resource_contract']
        self.assertEqual(contract['kernel'], kernel)
        self.assertEqual(contract['compile']['recursive_kernel_policy'], kernel)
        self.assertEqual(contract['compile']['schema'], 'rocq_incremental_agua_open_combined_profile_v1')
        self.assertEqual(contract['compile']['fixed_arguments']['audit_seconds'], 21600)
        self.assertEqual(contract['compile']['fixed_arguments']['audit_rss_gib'], 14)

    def test_boot_profile_selects_only_the_checked_return_branch(self):
        from rocq_plan_delta import unpack
        evidence = inc.CLOUD / 'evidence'
        base = (evidence / 'agua-elf-request-rows-v1/plan.json').read_bytes()

        def selection(name):
            raw, pins = unpack(base, json.loads((evidence / name / 'delta.json').read_bytes()))
            return inc.validate_plan(json.loads(raw), json.loads(pins))

        _, combined, prefix = selection('agua-open-combined-v2')
        _, pin, pins = selection('agua-pin-calls-v4')
        _, concrete, roots = selection('agua-concrete-return-v1')
        order, entries, targets = selection('agua-boot-audit-v1')
        self.assertEqual((len(order), len(targets), sum(len(v['imports']) for v in entries.values())),
                         (6237, 75, 82113))
        self.assertEqual(roots, ['AguaLELFConcreteTrace', 'AguaLPendingSliceApply'])
        self.assertEqual(pins, ['AguaLELFChildSource', 'AguaLELFBootTrace', 'AguaLPendingSliceSingle'])
        self.assertEqual(targets, prefix + roots[:1] + pins)
        self.assertEqual(tuple(targets), inc.BOOT_TARGETS)
        self.assertEqual(entries['AguaLELFChildSource']['sha256'], '074a0169488d0de8d7fe6fd163eef8085256a84db5b1710fcc0a9d50478356f9')
        trace = inc.closure(concrete, roots[:1])
        self.assertEqual((len(combined), len(pin), len(trace)), (6204, 6210, 6179))
        self.assertEqual(len(pin.keys() - combined.keys()), 31)
        self.assertEqual(trace - pin.keys() - combined.keys(),
                         {'AguaLELFConcreteSource', 'AguaLELFConcreteTrace'})
        self.assertEqual(entries.keys(), combined.keys() | pin.keys() | trace)
        for subset in (combined, pin, {m: concrete[m] for m in trace}):
            self.assertTrue(all(entries[m] == v for m, v in subset.items()))
        old = 'AguaLPendingSliceReturns'
        self.assertNotIn(old, trace)
        self.assertNotEqual(concrete[old], pin[old])
        inc.validate_profile('agua-open-combined', combined, prefix)
        inc.validate_profile('agua-boot', entries, targets)
        for bad in (prefix, targets[:-1], targets + targets[:1], targets[::-1], prefix + pins + roots[:1],
                    prefix + roots + pins):
            with self.assertRaisesRegex(RuntimeError, 'boot targets'):
                inc.validate_profile('agua-boot', entries, bad)
        for name, change in [(old, concrete[old]), ('AguaLELFConcreteSource', {'sha256': '0' * 64}),
                             ('AguaLELFConcreteTrace', {'imports': []}),
                             ('AguaLELFChildSource', {'imports': []}),
                             ('AguaLELFBootTrace', {'sha256': '0' * 64}),
                             ('AguaLPendingSliceSingle', {'imports': []}),
                             ('AguaLPendingPinNumber', {'sha256': '0' * 64}),
                             ('X64MainBootFrame', {'imports': []}),
                             ('AguaLELFChecker', {'sha256': '0' * 64})]:
            changed = {**entries, name: {**entries[name], **change}}
            with self.subTest(name=name), self.assertRaisesRegex(RuntimeError, 'boot dependency'):
                inc.validate_profile('agua-boot', changed, targets)

    def test_rows_profile_matches_two_complete_origin_plans(self):
        from rocq_plan_delta import unpack
        evidence = inc.CLOUD / 'evidence'
        base = (evidence / 'agua-elf-request-rows-v1/plan.json').read_bytes()

        def delta(name):
            return json.loads((evidence / name / 'delta.json').read_bytes())

        def selection(parent, name):
            raw, pins = unpack(parent, delta(name))
            return inc.validate_plan(json.loads(raw), json.loads(pins))

        shared, _ = unpack(base, delta('agua-output-report-v1'))
        _, boot, first = selection(base, 'agua-boot-audit-v1')
        _, rows, second = selection(shared, 'agua-live-rows-v5')
        order, entries, targets = selection(shared, 'agua-rows-audit-v1')
        self.assertEqual((len(boot), len(rows), len(rows.keys() & boot.keys())), (6237, 6841, 6210))
        self.assertEqual((len(order), len(targets), sum(len(v['imports']) for v in entries.values())),
                         (6868, 87, 90687))
        self.assertEqual((len(first), len(second)), (75, 12))
        self.assertEqual(targets, first + second)
        self.assertEqual(tuple(targets), inc.ROWS_TARGETS)
        self.assertEqual(entries, boot | rows)
        self.assertEqual(entries, rows | boot)
        self.assertEqual(inc.closure(entries, first), boot.keys())
        self.assertEqual(inc.closure(entries, second), rows.keys())
        inc.validate_profile('agua-boot', boot, first)
        inc.validate_profile('agua-rows', entries, targets)
        for bad in (first, second, second + first, targets[:-1], targets + targets[:1],
                    first + second[::-1], first[::-1] + second):
            with self.assertRaisesRegex(RuntimeError, 'rows targets'):
                inc.validate_profile('agua-rows', entries, bad)
        for name, change in [('AguaLELFConcreteTrace', {'sha256': '0' * 64}),
                             ('AguaLELFChecker', {'imports': []}),
                             ('AguaLPendingPromoteSites', {'imports': []}),
                             ('AguaLPendingFailedSite', {'sha256': '0' * 64}),
                             ('AguaLPendingWorkerLeafEffects', {'imports': []})]:
            changed = {**entries, name: {**entries[name], **change}}
            with self.subTest(name=name), self.assertRaisesRegex(RuntimeError, 'rows dependency'):
                inc.validate_profile('agua-rows', changed, targets)

    def test_effects_profile_extends_rows_with_exact_v8_graph(self):
        from rocq_plan_delta import unpack
        evidence = inc.CLOUD / 'evidence'

        def delta(name):
            return json.loads((evidence / name / 'delta.json').read_bytes())

        base = (evidence / 'agua-elf-request-rows-v1/plan.json').read_bytes()
        shared, _ = unpack(base, delta('agua-output-report-v1'))

        def selection(name):
            raw, pins = unpack(shared, delta(name))
            return inc.validate_plan(json.loads(raw), json.loads(pins))

        retained, rows, first = selection('agua-rows-audit-v1')
        added, effects, second = selection('agua-ordered-effects-v8')
        order, entries, targets = selection('agua-effects-audit-v1')
        self.assertEqual((len(first), len(second)), (87, 7))
        self.assertEqual((len(rows), len(effects), len(rows.keys() & effects.keys())), (6868, 3927, 3763))
        self.assertEqual((len(order), len(targets), sum(len(v['imports']) for v in entries.values())),
                         (7032, 94, 94739))
        self.assertEqual(order, retained + [m for m in added if m not in rows])
        self.assertEqual(targets, first + second)
        self.assertEqual(tuple(targets), inc.EFFECTS_TARGETS)
        self.assertEqual(entries, rows | effects)
        self.assertEqual(entries, effects | rows)
        self.assertEqual(inc.closure(entries, first), rows.keys())
        self.assertEqual(inc.closure(entries, second), effects.keys())
        inc.validate_profile('agua-rows', entries, first)
        inc.validate_profile('agua-effects', entries, targets)
        for bad in (first, second, second + first, targets[:-1], targets + targets[:1],
                    first + second[::-1], first[::-1] + second):
            with self.assertRaisesRegex(RuntimeError, 'effects targets'):
                inc.validate_profile('agua-effects', entries, bad)
        for name, change in [('AguaLELFChecker', {'imports': []}),
                             ('AguaLPendingPromoteReports', {'sha256': '0' * 64}),
                             ('X64DriverAnonymousReturn', {'imports': []}),
                             ('X64DriverRomChild', {'sha256': '0' * 64}),
                             ('AguaLPendingMissOrdered', {'imports': []})]:
            changed = {**entries, name: {**entries[name], **change}}
            with self.subTest(name=name), self.assertRaisesRegex(RuntimeError, 'effects dependency'):
                inc.validate_profile('agua-effects', changed, targets)

    def test_worker_reader_profile_joins_the_two_exact_plans(self):
        from rocq_plan_delta import unpack
        evidence = inc.CLOUD / 'evidence'

        def delta(name):
            return json.loads((evidence / name / 'delta.json').read_bytes())

        base = (evidence / 'agua-elf-request-rows-v1/plan.json').read_bytes()
        shared, _ = unpack(base, delta('agua-output-report-v1'))

        def selection(name):
            plan, pins = unpack(shared, delta(name))
            return inc.validate_plan(json.loads(plan), json.loads(pins))

        retained, effects, first = selection('agua-effects-audit-v2')
        added, joined, second = selection('agua-worker-reader-joined-v1')
        order, entries, targets = selection('agua-worker-reader-audit-v1')
        self.assertEqual((len(first), len(second)), (94, 21))
        self.assertEqual(second[:7], first[-7:])
        self.assertEqual(first + second[7:], targets)
        self.assertEqual(tuple(targets), inc.WORKER_READER_TARGETS)
        self.assertEqual((len(order), len(targets), sum(len(v['imports']) for v in entries.values())),
                         (7117, 108, 96572))
        self.assertEqual(order, retained + [m for m in added if m not in effects])
        self.assertEqual((len(effects), len(joined), len(joined.keys() - effects.keys())), (7032, 4012, 85))
        self.assertEqual(entries, effects | joined)
        self.assertEqual(entries, joined | effects)
        self.assertEqual(inc.closure(entries, first), effects.keys())
        self.assertEqual(inc.closure(entries, second), joined.keys())
        self.assertEqual(inc.closure(entries, second[:7]), joined.keys() & effects.keys())
        inc.validate_profile('agua-effects', effects, first)
        inc.validate_profile('agua-worker-reader', entries, targets)
        for bad in (first, second, first + second, targets[:-1], targets[1:], targets + targets[:1],
                    first + second[7:][::-1], first[::-1] + second[7:], first[:-7] + second[7:]):
            with self.assertRaisesRegex(RuntimeError, 'worker-reader targets'):
                inc.validate_profile('agua-worker-reader', entries, bad)
        for name, change in [('AguaLELFChecker', {'imports': []}),
                             ('AguaLPendingPromoteReports', {'sha256': '0' * 64}),
                             ('AguaLPendingMissOrdered', {'imports': []}),
                             ('AguaLPendingStackFrame', {'sha256': '0' * 64}),
                             ('AguaLPendingParamJoint', {'imports': []}),
                             ('X64DriverRomScan', {'sha256': '0' * 64})]:
            changed = {**entries, name: {**entries[name], **change}}
            with self.subTest(name=name), self.assertRaisesRegex(RuntimeError, 'worker-reader dependency'):
                inc.validate_profile('agua-worker-reader', changed, targets)

    def test_worker_copy_profile_preserves_all_three_source_graphs(self):
        from rocq_plan_delta import unpack
        evidence = inc.CLOUD / 'evidence'

        def delta(name):
            return json.loads((evidence / name / 'delta.json').read_bytes())

        base = (evidence / 'agua-elf-request-rows-v1/plan.json').read_bytes()
        shared, _ = unpack(base, delta('agua-output-report-v1'))

        def selection(name):
            plan, pins = unpack(shared, delta(name))
            return inc.validate_plan(json.loads(plan), json.loads(pins))

        prior, original, first = selection('agua-worker-reader-audit-v1')
        memo, worker, second = selection('agua-worker-copy-loop-v4')
        call, reader, third = selection('x64-rom-copy-loop-v9')
        order, entries, targets = selection('agua-worker-copy-selection-v1')
        self.assertEqual((len(first), len(second), len(third)), (108, 1, 1))
        self.assertEqual(targets, first + second + third)
        self.assertEqual(tuple(targets), inc.WORKER_COPY_TARGETS)
        self.assertEqual((len(order), sum(len(v['imports']) for v in entries.values())), (7182, 97968))
        self.assertEqual(entries, original | worker | reader)
        self.assertEqual(order, list(dict.fromkeys(prior + memo + call)))
        known = set()
        for group, source, count in [(first, original, 7117), (second, worker, 35), (third, reader, 30)]:
            self.assertEqual(inc.closure(entries, group), source.keys())
            self.assertEqual({k: entries[k] for k in source}, source)
            self.assertEqual(len(source.keys() - known), count)
            known.update(source)
        inc.validate_profile('agua-worker-copy', entries, targets)
        for bad in (first, first + second, first + third, first + third + second, targets + second,
                    first[::-1] + second + third):
            with self.assertRaisesRegex(RuntimeError, 'worker-copy targets'):
                inc.validate_profile('agua-worker-copy', entries, bad)
        for module in ['AguaLPendingParamJoint', 'AguaLPendingTempMemoTable', 'X64RomCommitRun',
                       'X64DriverRomStringCall', 'AguaLPendingTempMemoOrdered']:
            for change in [{'imports': []}, {'sha256': '0' * 64}]:
                changed = {**entries, module: {**entries[module], **change}}
                with self.subTest(module=module, change=change), self.assertRaisesRegex(
                        RuntimeError, 'worker-copy dependency'):
                    inc.validate_profile('agua-worker-copy', changed, targets)

    def test_worker_call_profile(self):
        from rocq_plan_delta import unpack
        evidence = inc.CLOUD / 'evidence'

        def delta(name):
            return json.loads((evidence / name / 'delta.json').read_bytes())

        shared, _ = unpack((evidence / 'agua-elf-request-rows-v1/plan.json').read_bytes(),
                           delta('agua-output-report-v1'))

        def selection(name):
            plan, pins = unpack(shared, delta(name))
            return inc.validate_plan(json.loads(plan), json.loads(pins))

        order, entries, targets = selection('agua-worker-call-audit-v1')
        self.assertEqual(tuple(targets), inc.WORKER_CALL_TARGETS)
        self.assertEqual((len(order), len(targets), sum(len(v['imports']) for v in entries.values())),
                         (7186, 112, 98068))
        prior_order, prior, first = selection('agua-worker-copy-selection-v1')
        inc.validate_profile('agua-worker-copy', prior, first)
        for name in ('agua-worker-copy-loop-v7', 'x64-rom-copy-loop-v10'):
            added, extra, roots = selection(name)
            self.assertEqual(len(extra.keys() - prior.keys()), 2)
            self.assertEqual(inc.closure(entries, roots), extra.keys())
            self.assertEqual({n: entries[n] for n in extra}, extra)
            prior_order.extend(n for n in added if n not in prior)
            prior.update(extra)
            first.extend(roots)
        self.assertEqual((order, entries, targets), (prior_order, prior, first))
        inc.validate_profile('agua-worker-call', entries, targets)
        for bad in (targets[:-1], targets[1:], targets[:-2] + targets[-2:][::-1], targets + targets[:1]):
            with self.assertRaisesRegex(RuntimeError, 'worker-call targets'):
                inc.validate_profile('agua-worker-call', entries, bad)
        for module in ['AguaLPendingTempSliceCalls', 'X64AbiMemRelHidden', *targets[-2:]]:
            for change in [{'imports': []}, {'sha256': '0' * 64}]:
                changed = {**entries, module: {**entries[module], **change}}
                with self.assertRaisesRegex(RuntimeError, 'worker-call dependency'):
                    inc.validate_profile('agua-worker-call', changed, targets)

    def test_worker_call_checks_retain_full_kernel_guards(self):
        self.check_extended_kernel_guards('agua-worker-call', 'WORKER_CALL')

    def test_worker_copy_checks_retain_full_kernel_guards(self):
        self.check_extended_kernel_guards('agua-worker-copy', 'WORKER_COPY')

    def test_worker_reader_checks_retain_full_kernel_guards(self):
        self.check_extended_kernel_guards('agua-worker-reader', 'WORKER_READER')

    def test_effects_checks_retain_full_kernel_guards(self):
        self.check_extended_kernel_guards('agua-effects', 'EFFECTS')

    def test_rows_checks_retain_full_kernel_guards(self):
        self.check_extended_kernel_guards('agua-rows', 'ROWS')

    def test_boot_checks_retain_full_kernel_guards(self):
        self.check_extended_kernel_guards('agua-boot', 'BOOT')

    def check_extended_kernel_guards(self, profile, symbol):
        kernel = inc.fresh.runner_policy(21600, 14 * inc.GIB)
        self.assertEqual(inc.policies(profile), inc.policies('agua-ordered'))
        self.assertEqual(inc.policies(profile, 'B', '0' * 64), inc.policies('agua', 'B', '0' * 64))
        self.assertEqual(kernel['reserve_bytes'], 7 * inc.GIB)
        self.assertEqual(kernel['sampling_seconds'], 0.1)
        digest = inc.closure_digest(self.plan['modules'], self.plan['targets'])
        log = 'CONTEXT SUMMARY\n' + ''.join('* ' + c + ' <none>\n' for c in inc.fresh.CATEGORIES)
        with patch.object(inc, symbol + '_TARGETS', ('B',)), patch.object(inc, symbol + '_CLOSURE_SHA256', digest):
            result, calls = self.fixture_build(profile=profile, kernel_log=log)
            with self.assertRaisesRegex(RuntimeError, 'assumption category'):
                self.fixture_build(profile=profile, build_name='unsafe',
                                   kernel_log='CONTEXT SUMMARY\n* Axioms: unsafe\n')
        commands = [c for c in calls if c[0] == str(self.tools['coqchk'])]
        self.assertEqual(commands, [[str(self.tools['coqchk']), '-o', '-R', '.', 'ConLeche', 'ConLeche.B']])
        self.assertTrue(result['recursive_kernel_checked'])
        self.assertFalse(result['proof_acceptance'] or result['full_port_complete'])
        self.assertFalse(json.loads((self.root / 'unsafe/result.json').read_bytes())['recursive_kernel_checked'])
        self.assertEqual(json.loads(Path(result['kernel_receipt']['receipt']).read_bytes())['policy'], kernel)
        contract = json.loads((self.root / 'build/identity.json').read_bytes())['resource_contract']
        self.assertEqual(contract['kernel'], kernel)
        self.assertEqual(contract['compile']['recursive_kernel_policy'], kernel)
        self.assertEqual(contract['compile']['schema'], 'rocq_incremental_agua_' + symbol.lower() + '_profile_v1')
        self.assertEqual(contract['compile']['fixed_arguments']['audit_seconds'], 21600)
        self.assertEqual(contract['compile']['fixed_arguments']['audit_rss_gib'], 14)

    def verdict_fixture(self, log):
        self.add_elf_target()
        for name in sorted(inc.VERDICT_TARGETS):
            source = self.root / (name + '.v')
            source.write_text('fixture ' + name)
            self.plan['order'].append(name)
            self.plan['module_count'] += 1
            self.plan['modules'][name] = {'path': str(source), 'sha256': inc.sha(source),
                                          'imports': ['AguaLELFChecker']}
        self.plan['targets'] = sorted(inc.VERDICT_TARGETS)
        # Substitute only the synthetic ELF graph fingerprint in this fixture.
        digest = inc.elf_closure_digest(self.plan['modules'])
        with patch.object(inc, 'ELF_CLOSURE_SHA256', digest):
            return self.fixture_build(profile='agua-verdict', kernel_log=log)

    def test_verdict_one_recursive_call_preserves_limits_and_trace(self):
        log = '  checking cst:ConLeche.Foo\nCONTEXT SUMMARY\n'
        log += ''.join('* ' + c + ' <none>\n' for c in inc.fresh.CATEGORIES)
        result, calls = self.verdict_fixture(log)
        self.assertTrue(result['recursive_kernel_checked'])
        self.assertFalse(result['proof_acceptance'] or result['full_port_complete'])
        kernel = [c for c in calls if c[0] == str(self.tools['coqchk'])]
        self.assertEqual(kernel, [[str(self.tools['coqchk']), '-o', '-R', '.', 'ConLeche',
                                   *['ConLeche.' + n for n in self.plan['targets']]]])
        expected = inc.fresh.runner_policy(14400, 10 * inc.GIB)
        identity = json.loads((self.root / 'build/identity.json').read_text())
        self.assertEqual(identity['profile'], 'agua-verdict')
        contract = identity['resource_contract']
        self.assertEqual(contract['kernel'], expected)
        self.assertEqual(contract['compile']['recursive_kernel_policy'], expected)
        self.assertEqual(contract['compile']['fixed_arguments'],
                         dict(inc.fresh.PROFILE, audit_seconds=14400, audit_rss_gib=10))
        receipt = json.loads(Path(result['kernel_receipt']['receipt']).read_text())
        self.assertEqual(receipt['policy'], expected)

    def test_verdict_rejects_incomplete_log(self):
        with self.assertRaisesRegex(RuntimeError, 'missing or repeated kernel'):
            self.verdict_fixture('  checking cst:ConLeche.Foo\n')
        result = json.loads((self.root / 'build/result.json').read_text())
        self.assertFalse(result['recursive_kernel_checked'])

    def test_compile_only_scans_once_and_preserves_final_checks(self):
        with patch.object(inc.Origins, 'recheck', autospec=True, side_effect=inc.Origins.recheck) as recheck:
            self.fixture_build(library_scans=[self.libraries])
            self.assertEqual(recheck.call_count, 1)
        with self.assertRaisesRegex(RuntimeError, 'toolchain changed'):
            self.fixture_build(build_name='changed', library_scans=[{}])

    def test_kernel_checks_before_and_after_and_withholds_credit_if_library_changed(self):
        log = 'CONTEXT SUMMARY\n' + ''.join('* ' + c + ' <none>\n' for c in inc.fresh.CATEGORIES)
        with patch.object(inc.Origins, 'recheck', autospec=True, side_effect=inc.Origins.recheck) as recheck:
            with self.assertRaisesRegex(RuntimeError, 'toolchain changed'):
                self.fixture_build(kernel_log=log, library_scans=[self.libraries, {}])
            self.assertEqual(recheck.call_count, 2)
        result = json.loads((self.root / 'build/result.json').read_text())
        self.assertEqual(result['status'], 'failed')
        self.assertFalse(result['recursive_kernel_checked'])

    def test_compile_only_reuses_valid_compiles_without_kernel_credit(self):
        result, calls = self.fixture_build()
        self.assertEqual(result['reused_modules'], ['A', 'B'])
        self.assertEqual(result['compiled_modules'], [])
        self.assertEqual(result['status'], 'compiled_diagnostic_not_kernel_checked')
        self.assertFalse(result['recursive_kernel_checked'])
        self.assertFalse(result['partial_certificate_issued'])
        self.assertFalse(result['proof_acceptance'])
        self.assertFalse(any(Path(c[0]).name == 'coqchk' for c in calls))

    def test_changed_source_recompiles_it_and_its_dependent(self):
        result, calls = self.fixture_build(change_a=True)
        self.assertEqual(result['compiled_modules'], ['A', 'B'])
        self.assertEqual(result['reused_modules'], [])
        self.assertEqual([c[-1] for c in calls if c[1:2] == ['-q']], ['A.v', 'B.v'])

    def test_modified_copied_marker_rejected_before_final_credit(self):
        with self.assertRaisesRegex(RuntimeError, 'compiled/copied marker changed'):
            self.fixture_build(tamper_copied_marker=True)
        result = json.loads((self.root / 'build/result.json').read_text())
        self.assertEqual(result['status'], 'failed')
        self.assertFalse(result['recursive_kernel_checked'])

    def test_live_plan_edits_allow_successive_incremental_copy_reuse(self):
        first, _ = self.fixture_build(change_a=True)
        self.assertEqual(first['compiled_modules'], ['A', 'B'])
        original = self.origins(self.root / 'build').module(self.root / 'build', 'B')['original_compile_receipt']
        (self.root / 'plan.json').write_text('next external draft')
        (self.root / 'pins.json').write_text('{}')
        # Original receipts refer to build-local copies, not the edited live controls.
        self.assertEqual(self.origins(self.root / 'build').module(self.root / 'build', 'B')['original_compile_receipt'], original)
        second, _ = self.fixture_build(change_a=True, origin_directory=self.root / 'build', build_name='second')
        third, _ = self.fixture_build(change_a=True, origin_directory=self.root / 'second', build_name='third')
        for result in (second, third):
            self.assertEqual(result['reused_modules'], ['A', 'B'])
            self.assertEqual(result['compiled_modules'], [])
        self.assertEqual(self.origins(self.root / 'third').module(self.root / 'third', 'B')['original_compile_receipt'], original)


if __name__ == '__main__':
    unittest.main()
