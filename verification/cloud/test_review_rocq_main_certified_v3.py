#!/usr/bin/env python3
"""Isolated fake completed audits; no actual Main/prefix/proof access.

The inherited fixture installs an actual-native-read denial audit hook. The
auditor runs under an extended read-only/process/lock guard. Intentional race
injections use saved write primitives confined to each temporary fixture.
"""
import sys
sys.dont_write_bytecode = True
import copy
from contextlib import contextmanager, ExitStack
import io
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import review_rocq_main_certified_v3 as candidate
from test_rocq_extend_main_certified_v3 import ConsumerCase, candidate as producer
from test_review_rocq_extension_v3 import readonly
from test_rocq_extend import put, sha

WRITE_OPEN, CHMOD, MKDIR, UNLINK, SYMLINK = io.open, os.chmod, os.mkdir, os.unlink, os.symlink

@contextmanager
def audit_readonly():
    with readonly(), ExitStack() as stack:
        for target in ('subprocess.run', 'rocq_extend_main_certified_v3.run', 'rocq_extend_main_certified_v3.main',
                       'rocq_main_origin_certificate_v5.issue', 'rocq_main_origin_certificate_v5.durable_json',
                       'os.link', 'os.symlink', 'os.truncate', 'os.utime'):
            stack.enter_context(patch(target, side_effect=AssertionError('completed auditor write/process forbidden: ' + target)))
        yield

class Case:
    def __init__(self, base, transform=None):
        self.base = base
        self.consumer = ConsumerCase(base)
        if transform:
            transform(self.consumer)
            self.consumer.refresh()
        self.consumer.run()
        self.build, self.prefix = self.consumer.build, self.consumer.old.main.prefix
        self.result = self.build / candidate.RESULT_NAME
        self.launch = base / 'SYNTHETIC-consumer-launch.json'
        self.source_review = candidate.CLOUD / 'rocq-main-certified-consumer-root-source-review-v3.json'
        self.anchors = [sha(self.result), sha(self.build / 'identity.json'), sha(self.build / 'request.json')]
        request = producer.ext.read(self.build / 'request.json')
        argv = ['python3', str(candidate.PRODUCER)]
        for key in ('certificate', 'certificate_sha256', 'plan', 'plan_sha256', 'source_pins', 'source_pins_sha256', 'prefix', 'build'):
            argv += ['--' + key.replace('_', '-'), request[key]]
        for root in request['source_root']:
            argv += ['--source-root', root]
        put(self.launch, {'schema': 'rocq_certified_main_extension_reviewed_launch_v3', 'command_argv': argv,
            'consumer': candidate.reference(candidate.PRODUCER, candidate.PRODUCER_SHA),
            'issuer': candidate.reference(candidate.ISSUER, candidate.ISSUER_SHA),
            'source_review': candidate.reference(self.source_review, candidate.SOURCE_REVIEW_SHA),
            'certificate': candidate.reference(request['certificate'], request['certificate_sha256']),
            'plan': candidate.reference(request['plan'], request['plan_sha256']),
            'source_pins': candidate.reference(request['source_pins'], request['source_pins_sha256']),
            'prefix': request['prefix'], 'build': request['build'], 'source_root': request['source_root'],
            'resource_contract': candidate.resource_contract(), 'execution_authorization': True, **candidate.FLAGS})
        self.launch_sha = sha(self.launch)

    def audit(self):
        with audit_readonly():
            return candidate.verify_completed(self.result, *self.anchors, self.prefix,
                self.consumer.certificate, self.consumer.issued['certificate_sha256'],
                self.launch, self.launch_sha, self.source_review, candidate.SOURCE_REVIEW_SHA)

    def replace(self, path, content):
        path = Path(path)
        assert path.is_relative_to(self.base), 'attack writes must be temporary only'
        CHMOD(path, 0o644)
        with WRITE_OPEN(path, 'w') as stream:
            stream.write(content)

    def mutate_json(self, path, change):
        row = producer.ext.read(path)
        change(row)
        self.replace(path, json.dumps(row, indent=2, sort_keys=True) + '\n')

    def reanchor(self):
        self.anchors = [sha(self.result), sha(self.build / 'identity.json'), sha(self.build / 'request.json')]

    def mutate_result(self, change):
        self.mutate_json(self.result, change); self.reanchor()

    def rehash_command(self, label, change=None, log=None):
        result = producer.ext.read(self.result)
        ref = next(row for row in result['commands'] if row['label'] == label)
        path = Path(ref['receipt'])
        row = producer.ext.read(path)
        if change:
            change(row)
        if log is not None:
            self.replace(path.with_name('command.log'), log)
        request = producer.ext.read(path.with_name('request.json'))
        for key in ('command', 'cwd', 'executable', 'inputs', 'expected_outputs', 'runner_sha256', 'policy'):
            request[key] = row[key]
        self.replace(path.with_name('request.json'), json.dumps(request))
        row['evidence_files'] = {name: sha(path.with_name(name)) for name in row['evidence_files']}
        self.replace(path, json.dumps(row))
        digest = sha(path); ref['receipt_sha256'] = digest
        if label.startswith('compile_'):
            self.mutate_json(self.build / 'compiled' / (label[8:] + '.json'), lambda m: m.update(receipt_sha256=digest))
        elif label == 'recursive_kernel':
            result['kernel_receipt']['receipt_sha256'] = digest
        else:
            self.mutate_json(self.build / ('coqdep.json' if label == 'coqdep_sort' else 'dependency-adjacency.json'),
                             lambda m: m.update(receipt_sha256=digest))
        self.replace(self.result, json.dumps(result)); self.reanchor()

    def add_prefix(self, alias=False):
        if alias:
            target = self.base / 'unlisted-library-directory'; MKDIR(target)
            with WRITE_OPEN(target / 'Unlisted.cmi', 'w') as stream: stream.write('SYNTHETIC HIDDEN LIBRARY')
            SYMLINK(target, self.prefix / 'lib/unlisted-directory-alias', target_is_directory=True)
        else:
            with WRITE_OPEN(self.prefix / 'lib/unlisted.cmi', 'w') as stream: stream.write('SYNTHETIC NEW LIBRARY')


class CompletedAuditTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='synthetic-certified-main-readonly-')
        self.addCleanup(self.tmp.cleanup); self.base = Path(self.tmp.name)
        for target in ('linux_job.run', 'subprocess.Popen', 'subprocess.run', 'fcntl.flock'):
            guard = patch(target, side_effect=AssertionError('real proof/process/lock forbidden'))
            guard.start(); self.addCleanup(guard.stop)

    def case(self, transform=None):
        return Case(self.base, transform)

    def test_complete_mixed_both_lineages_readonly_exact_anchors(self):
        c = self.case()
        before = {str(p): sha(p) for p in self.base.rglob('*') if p.is_file()}
        report = c.audit()
        self.assertEqual((report['result']['reused_modules'], report['result']['compiled_modules']), (3, 1))
        self.assertEqual(report['anchors']['result']['sha256'], c.anchors[0])
        self.assertEqual(report['anchors']['certificate']['sha256'], c.consumer.issued['certificate_sha256'])
        self.assertEqual(report['resource_policies']['compile_FixtureD']['rss_cap_bytes'], 12 * 1024 ** 3)
        self.assertEqual(report['resource_policies']['recursive_kernel']['rss_cap_bytes'], 16 * 1024 ** 3)
        origin = report['origin_certificate']['payload']['modules']
        self.assertEqual(origin['FixtureA']['kind'], 'original_compiled_partial_then_main_copied')
        self.assertEqual(origin['FixtureB']['kind'], 'main_compiled')
        for key in ('proof_acceptance', 'full_port_complete', 'usable_as_origin', 'compiler_or_kernel_executed'):
            self.assertIs(report[key], False)
        self.assertEqual(before, {str(p): sha(p) for p in self.base.rglob('*') if p.is_file()})

    def test_all_reused_still_requires_complete_kernel(self):
        def transform(c):
            c.plan['modules'].pop('FixtureD'); c.plan['order'].remove('FixtureD'); c.plan['targets'] = ['FixtureC']
        c = self.case(transform); report = c.audit()
        self.assertEqual(report['result']['compiled_modules'], 0)
        self.assertEqual([row['label'] for row in report['result']['commands']], ['coqdep_sort', 'coqdep_adjacency', 'recursive_kernel'])
        c.mutate_result(lambda row: row.pop('kernel_receipt'))
        with self.assertRaises((RuntimeError, KeyError)): c.audit()

    def test_changed_source_invalidates_transitive_dependents(self):
        def transform(c):
            source = self.base / 'changed-B.v'; source.write_text('(* SYNTHETIC CHANGED B *)\n')
            c.plan['modules']['FixtureB'].update(path=str(source), sha256=sha(source))
        c = self.case(transform); report = c.audit()
        self.assertEqual((report['result']['reused_modules'], report['result']['compiled_modules']), (1, 3))

    def test_changed_adjacency_invalidates_dependents(self):
        def transform(c): c.plan['modules']['FixtureC']['imports'] = ['FixtureA', 'FixtureB']
        c = self.case(transform); report = c.audit()
        self.assertEqual((report['result']['reused_modules'], report['result']['compiled_modules']), (2, 2))

    def test_explicit_anchors_fail_before_origin(self):
        with patch.object(candidate.issuer, 'verify_certificate', side_effect=AssertionError('anchor guard must precede origin')):
            for position in (1, 2, 3, 6, 8, 10):
                args = [self.base / 'missing-result.json', '0' * 64, '0' * 64, '0' * 64, self.base,
                        self.base / 'cert.json', '0' * 64, self.base / 'launch.json', '0' * 64,
                        candidate.CLOUD / 'review.json', '0' * 64]
                for value in (None, '', 'A' * 64, True):
                    args[position] = value
                    with self.subTest(position=position, value=value), self.assertRaises(RuntimeError):
                        candidate.verify_completed(*args)

    def test_strict_terminal_unknown_types_old_schema_and_not_passed(self):
        c = self.case(); original = c.result.read_text()
        changes = [lambda r: r.update(extra=True), lambda r: r.update(full_port_complete=0),
                   lambda r: r.update(source_modules=True), lambda r: r.update(usable_as_origin=True),
                   lambda r: r.update(status='not_passed'), lambda r: r.update(schema='rocq_certified_main_extension_result_v2')]
        for change in changes:
            c.replace(c.result, original); c.mutate_result(change)
            with self.subTest(change=change), self.assertRaises(RuntimeError): c.audit()

    def test_duplicate_nonfinite_json_refused(self):
        c = self.case(); original = c.result.read_text()
        for content in ('{"status":1,"status":2}', '{"unknown":NaN}', '{"unknown":1e999}'):
            c.replace(c.result, content); c.reanchor()
            with self.assertRaises(RuntimeError): c.audit()
        c.replace(c.result, original)

    def test_reviewed_launch_rejects_unknown_duplicate_reordered_targets_and_wrong_authorization(self):
        c = self.case(); original = c.launch.read_text()
        changes = [lambda r: r['command_argv'].extend(['--prefix', str(c.prefix)]),
                   lambda r: r['command_argv'].extend(['--resume', 'true']),
                   lambda r: r['command_argv'].__setitem__(0, 'sh'),
                   lambda r: r.update(execution_authorization=False),
                   lambda r: r['certificate'].update(sha256='0' * 64),
                   lambda r: r['resource_contract'].update(unknown=1)]
        for change in changes:
            c.replace(c.launch, original); c.mutate_json(c.launch, change); c.launch_sha = sha(c.launch)
            with self.assertRaises(RuntimeError): c.audit()

    def test_missing_extra_reordered_command_sequence(self):
        c = self.case(); original = c.result.read_text()
        for change in (lambda r: r['commands'].pop(), lambda r: r['commands'].append(r['commands'][0]),
                       lambda r: r['commands'].reverse()):
            c.replace(c.result, original); c.mutate_result(change)
            with self.assertRaises(RuntimeError): c.audit()

    def test_internally_rehashed_wrong_resource_policy(self):
        c = self.case()
        c.rehash_command('compile_FixtureD', lambda r: r.update(policy=producer.profile.runner_policy(300, 4 * 1024 ** 3)))
        c.mutate_json(c.build / 'compiled/FixtureD.json', lambda r: r.update(resource_policy=producer.profile.runner_policy(300, 4 * 1024 ** 3)))
        with self.assertRaisesRegex(RuntimeError, 'policy'): c.audit()

    def test_internally_rehashed_omitted_compile_prerequisite(self):
        c = self.case()
        c.rehash_command('compile_FixtureD', lambda r: r['inputs'].pop(str(c.build / 'FixtureC.vo')))
        with self.assertRaisesRegex(RuntimeError, 'linkage'): c.audit()

    def test_internally_rehashed_bad_actual_dependency_adjacency(self):
        c = self.case()
        c.rehash_command('coqdep_adjacency', log=''.join(name + '.vo: ' + name + '.v\n' for name in c.consumer.plan['order']))
        with self.assertRaises(RuntimeError): c.audit()

    def test_unsafe_or_missing_actual_kernel_summary(self):
        c = self.case()
        c.rehash_command('recursive_kernel', log='')
        with self.assertRaises(RuntimeError): c.audit()

    def test_failed_child_even_rehashed(self):
        c = self.case(); c.rehash_command('recursive_kernel', lambda r: r.update(exit_code=1, status='command_failed', failure='synthetic'))
        with self.assertRaises(RuntimeError): c.audit()

    def test_wrong_destination_prerequisite_object(self):
        c = self.case(); c.replace(c.build / 'FixtureB.vo', 'SYNTHETIC WRONG DESTINATION OBJECT')
        with self.assertRaises(RuntimeError): c.audit()

    def test_copy_lineage_mutation(self):
        c = self.case(); c.mutate_json(c.build / 'copies/FixtureA.json', lambda r: r['certified_module_with_complete_lineage'].update(kind='main_compiled'))
        with self.assertRaises(RuntimeError): c.audit()

    def test_initial_prefix_nested_alias_rejected(self):
        c = self.case(); c.add_prefix(True)
        with self.assertRaisesRegex(RuntimeError, 'nested toolchain'): c.audit()

    def test_initial_prefix_new_file_rejected(self):
        c = self.case(); c.add_prefix()
        with self.assertRaises(RuntimeError): c.audit()

    def test_initial_snapshot_extra_empty_directory(self):
        c = self.case(); (c.build / 'origin-evidence/extra-empty').mkdir()
        with self.assertRaisesRegex(RuntimeError, 'snapshot'): c.audit()

    def test_initial_object_hardlink_rejected(self):
        c = self.case(); (self.base / 'outside-link').hardlink_to(c.build / 'FixtureA.vo')
        with self.assertRaisesRegex(RuntimeError, 'single-link'): c.audit()

    def test_actual_kernel_and_prior_raw_share_one_observer(self):
        c = self.case(); original = candidate.review.check_receipt; seen = []
        def checked(audit, ref, argv, build, *args, **kwargs):
            result = original(audit, ref, argv, build, *args, **kwargs)
            if Path(build) == c.build and Path(argv[0]).name == 'coqchk':
                attempt = Path(ref['receipt']).parent
                for name in ('receipt.json', 'request.json', 'admission.json', 'final-memory.json', 'samples.jsonl', 'command.log'):
                    self.assertIn(str(attempt / name), audit.metadata)
                for label in ('compile_FixtureD', 'coqdep_sort', 'coqdep_adjacency'):
                    row = next(r for r in producer.ext.read(c.result)['commands'] if r['label'] == label)
                    self.assertIn(str(Path(row['receipt']).parent / 'command.log'), audit.metadata)
                seen.append(audit)
            return result
        with patch.object(candidate.review, 'check_receipt', side_effect=checked): c.audit()
        self.assertEqual(len(seen), 2); self.assertIs(seen[0], seen[1])

    def late(self, mode):
        c = self.case(); original = candidate.reconstruct; passes = 0; changed = False
        def reconstructed(*args, **kwargs):
            nonlocal passes, changed
            result = original(*args, **kwargs); passes += 1
            if passes == 2:
                rows = producer.ext.read(c.result)['commands']
                if mode in ('kernel_log', 'compiler_log', 'kernel_raw'):
                    label = 'compile_FixtureD' if mode == 'compiler_log' else 'recursive_kernel'
                    attempt = Path(next(r for r in rows if r['label'] == label)['receipt']).parent
                    if mode == 'kernel_raw':
                        with WRITE_OPEN(attempt / 'extra-raw.txt', 'w') as stream: stream.write('SYNTHETIC LATE RAW')
                    else: c.replace(attempt / 'command.log', (attempt / 'command.log').read_text() + ' \n')
                elif mode == 'attempt': MKDIR(c.build / 'evidence/unlisted-attempt')
                elif mode == 'object':
                    with WRITE_OPEN(c.build / 'Unlisted.vo', 'w') as stream: stream.write('SYNTHETIC EXTRA OBJECT')
                elif mode == 'marker':
                    with WRITE_OPEN(c.build / 'compiled/Unlisted.json', 'w') as stream: stream.write('{}')
                elif mode == 'snapshot_inode':
                    path = next((c.build / 'origin-evidence').rglob('*.json')); content = path.read_text()
                    UNLINK(path)
                    with WRITE_OPEN(path, 'w') as stream: stream.write(content)
                elif mode == 'result_anchor': c.replace(c.result, c.result.read_text() + ' \n')
                elif mode == 'current_source': c.replace(self.base / 'FixtureD.v', 'CHANGED LATE SOURCE')
                changed = True
            return result
        with patch.object(candidate, 'reconstruct', side_effect=reconstructed):
            with self.assertRaises(RuntimeError): c.audit()
        self.assertEqual(passes, 2); self.assertTrue(changed)

    def final_prefix(self, alias):
        c = self.case(); original = candidate.Observation.recheck; calls = 0
        def rechecked(audit):
            nonlocal calls
            result = original(audit); calls += 1
            if calls == 2: c.add_prefix(alias)
            return result
        with patch.object(candidate.Observation, 'recheck', new=rechecked):
            with self.assertRaises(RuntimeError): c.audit()
        self.assertEqual(calls, 2)

    def test_final_prefix_alias_after_last_provenance_callback(self): self.final_prefix(True)
    def test_final_prefix_membership_after_last_provenance_callback(self): self.final_prefix(False)

for _mode in ('kernel_log', 'compiler_log', 'kernel_raw', 'attempt', 'object', 'marker', 'snapshot_inode', 'result_anchor', 'current_source'):
    def make(mode):
        def test(self): self.late(mode)
        return test
    setattr(CompletedAuditTests, 'test_late_' + _mode + '_refused', make(_mode))

if __name__ == '__main__':
    unittest.main()
