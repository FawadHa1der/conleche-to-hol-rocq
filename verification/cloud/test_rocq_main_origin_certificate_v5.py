#!/usr/bin/env python3
"""Isolated synthetic certificate fixtures; never execute a real proof or lock."""
import sys
sys.dont_write_bytecode = True
import copy
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

def deny_actual_native_evidence(event, args):
    if event == 'open' and args and isinstance(args[0], (str, bytes)):
        name = args[0].decode() if isinstance(args[0], bytes) else args[0]
        if Path(name).absolute().is_relative_to('/workspace/.proof-native'):
            raise AssertionError('actual Main/native evidence access forbidden')

sys.addaudithook(deny_actual_native_evidence)

import rocq_main_origin_certificate_v5 as candidate
from test_review_rocq_main_extension import Case
from test_review_rocq_extension_v3 import readonly
from test_rocq_extend import put, sha

class CertificateCase:
    def __init__(self, base, all_reused=False):
        self.base = base
        self.main = Case(base, all_reused=all_reused)
        self.main.rewrite_command_receipt('recursive_kernel', lambda row: row.update(
            leader={'pid': 987654321, 'pgrp': 987654321, 'start_ticks': 12345,
                    'ppid': 1, 'state': 'R', 'rss_bytes': 1},
            finished_utc='2026-01-01T00:00:01Z'))
        self.consumer = base / 'rocq_extend_main_certified_v3.py'
        self.consumer.write_text('# SYNTHETIC SOURCE; NEVER EXECUTED\n')
        self.paths = {name: base / (name + '.json') for name in
                      ('audit', 'acceptance', 'terminal', 'launch', 'consumer_review')}
        self.paths.update(result=self.main.result_path, identity=self.main.identity_path,
                          request=self.main.request_path, consumer_source=self.consumer)
        self.raw = {}
        for name in ('launch_review', 'outer_log', 'collection', 'correspondence', 'group_observation'):
            self.raw[name] = base / (name + '.txt')
            self.raw[name].write_text('SYNTHETIC COORDINATOR EVIDENCE; NOT ACTUAL ACCEPTANCE\n')
        self.audit_report = self.main.audit()
        put(self.paths['audit'], self.audit_report)
        original_launch = candidate.main_audit.full.read(self.main.launch_path)
        self.argv = original_launch['command_argv']
        identity = candidate.main_audit.full.read(self.main.identity_path)
        result = candidate.main_audit.full.read(self.main.result_path)
        endpoint = {'source_plan_sha256': identity['plan_sha256'],
                    'source_pins_sha256': identity['source_pins_sha256'], 'targets': result['targets'],
                    'kernel_receipt': result['kernel_receipt'], 'auditor_sha256': candidate.AUDITOR_SHA}
        put(self.paths['launch'], {
            'schema': 'rocq_main_origin_launch_authorization_v1', 'status': 'reviewed_main_launch',
            'command_argv': self.argv, 'review_evidence': self.reference(self.raw['launch_review']),
            'driver_sha256': candidate.main_audit.PRODUCER_SHA, 'plan_sha256': identity['plan_sha256'],
            'source_pins_sha256': identity['source_pins_sha256'],
            'partial_certificate_sha256': identity['partial_certificate_sha256'],
            'resource_contract': candidate.main_audit.partial.resource_contract(), **candidate.FLAGS})
        self.observation_path = base / 'post-terminal-group.json'
        put(self.observation_path, {'schema': 'rocq_main_kernel_group_observation_v1',
            'status': 'observed_absent_after_outer_collection', 'kernel_receipt': result['kernel_receipt'],
            'leader_identity': {'pid': 987654321, 'pgrp': 987654321, 'start_ticks': 12345},
            'collection_evidence': self.reference(self.raw['collection']),
            'outer_collected_utc': '2026-01-01T00:00:02Z', 'observed_utc': '2026-01-01T00:00:03Z',
            'matching_leader_present': False, 'observed_group_members': [],
            'observation_evidence': self.reference(self.raw['group_observation']), **candidate.FLAGS})
        put(self.paths['terminal'], {
            'schema': 'rocq_main_origin_terminal_v1', 'status': 'outer_exit_collected',
            'process_handle': 'SYNTHETIC-NOT-A-PROCESS', 'exit_code': 0, 'child_group_absent': True,
            'command_argv': self.argv, 'main_bindings': {key: self.reference(self.paths[key]) for key in ('result', 'identity', 'request', 'audit', 'launch')},
            'outer_log': self.reference(self.raw['outer_log']), 'collection_evidence': self.reference(self.raw['collection']),
            'collected_utc': '2026-01-01T00:00:02Z', 'child_group_observation': self.reference(self.observation_path),
            **endpoint, **candidate.FLAGS})
        put(self.paths['acceptance'], {
            'schema': 'rocq_main_bounded_acceptance_v1', 'status': 'bounded_source_and_execution_accepted',
            'bindings': {key: self.reference(self.paths[key]) for key in ('result', 'identity', 'request', 'audit', 'terminal', 'launch')},
            **endpoint, 'source_modules': result['source_modules'],
            'correspondence_scope': {'review_evidence': self.reference(self.raw['correspondence']),
                'accepted_claims': ['SYNTHETIC FIXTURE ONLY'], 'open_obligations': ['NO REAL PROOF WAS EXECUTED']},
            'scope': 'exact_main_generation_only_no_full_port_claim', **candidate.FLAGS})
        put(self.paths['consumer_review'], {
            'schema': 'rocq_main_origin_consumer_authorization_v1',
            'status': 'source_reviewed_for_one_generation_origin', 'issuer': candidate.ISSUER,
            'consumer': self.reference(self.consumer), 'origin_schema': candidate.SCHEMA,
            'future_full_recursive_kernel_required': True, 'supports_origin_chaining': False,
            'supports_resume': False, 'supports_relocation': False, **candidate.FLAGS})
        self.request_path = base / 'certificate-request.json'
        self.destination = base / 'certificate'
        self.refresh_request()

    @staticmethod
    def reference(path):
        return {'path': str(path), 'sha256': sha(path)}

    def refresh_request(self):
        self.spec = {'schema': candidate.REQUEST_SCHEMA, 'prefix': str(self.main.prefix),
                     'bindings': {key: self.reference(path) for key, path in self.paths.items()}, **candidate.FLAGS}
        put(self.request_path, self.spec)
        self.request_sha = sha(self.request_path)

    def mutate(self, key, change, reanchor=True):
        path = self.paths[key]
        row = candidate.main_audit.full.read(path)
        change(row)
        path.chmod(0o644)
        put(path, row)
        if reanchor:
            self.refresh_request()

    def verify_request(self):
        with patch.object(candidate, 'CONSUMER_SOURCE', self.consumer), readonly():
            return candidate.verify_request(self.request_path, self.request_sha)

    def issue(self):
        with patch.object(candidate, 'CONSUMER_SOURCE', self.consumer):
            return candidate.issue(self.request_path, self.request_sha, self.destination)

    def verify(self, digest=None):
        path = self.destination / 'main-origin-certificate.json'
        with patch.object(candidate, 'CONSUMER_SOURCE', self.consumer), readonly():
            return candidate.verify_certificate(path, digest or sha(path))

class CertificateTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='synthetic-main-certificate-')
        self.addCleanup(self.tmp.cleanup)
        self.base = Path(self.tmp.name)
        for name in ('linux_job.run', 'subprocess.Popen', 'fcntl.flock'):
            block = patch(name, side_effect=AssertionError('real process/proof/lock forbidden'))
            block.start(); self.addCleanup(block.stop)

    def case(self, all_reused=False):
        return CertificateCase(self.base, all_reused)

    def test_complete_two_kind_lineage_readonly(self):
        c = self.case()
        before = {str(p): sha(p) for p in self.base.rglob('*') if p.is_file()}
        _, origin = c.verify_request()
        self.assertEqual(origin['modules']['FixtureA']['kind'], 'original_compiled_partial_then_main_copied')
        self.assertEqual(origin['modules']['FixtureB']['kind'], 'main_compiled')
        copied = origin['modules']['FixtureA']['complete_main_copy_record']
        for field in ('original_compile_receipt', 'original_compile_marker', 'partial_copy_record',
                      'partial_kernel_receipt', 'partial_certificate', 'partial_preflight'):
            self.assertIn(field, copied)
        self.assertEqual(origin['modules']['FixtureB']['main_prerequisites']['FixtureA']['object_sha256'],
                         origin['modules']['FixtureA']['object_sha256'])
        self.assertTrue(origin['future_full_recursive_kernel_required'])
        self.assertFalse(origin['proof_acceptance']); self.assertFalse(origin['full_port_complete'])
        self.assertEqual(before, {str(p): sha(p) for p in self.base.rglob('*') if p.is_file()})

    def test_issue_then_strict_readonly_validation_and_no_resume(self):
        c = self.case(); issued = c.issue(); verified = c.verify(issued['certificate_sha256'])
        self.assertEqual(set(verified['payload']['modules']), {'FixtureA', 'FixtureB', 'FixtureC'})
        self.assertEqual(verified['usable_only_by'], c.reference(c.consumer))
        self.assertFalse(verified['compiler_or_kernel_executed'])
        with self.assertRaisesRegex(RuntimeError, 'no resume'): c.issue()

    def test_all_reused_still_binds_complete_main_kernel(self):
        c = self.case(True); _, origin = c.verify_request()
        self.assertEqual(list(origin['modules']), ['FixtureA'])
        self.assertIn('kernel_receipt', origin)
        c.main.mutate_json(c.main.result_path, lambda row: row.pop('kernel_receipt'))
        c.refresh_request()
        with self.assertRaises((RuntimeError, KeyError)): c.verify_request()

    def test_every_explicit_anchor_required_before_output(self):
        c = self.case()
        for key in candidate.REF_KEYS:
            for value in (None, '', 'A' * 64, '0' * 63, '0' * 64):
                row = copy.deepcopy(c.spec); row['bindings'][key]['sha256'] = value
                put(c.request_path, row); c.request_sha = sha(c.request_path)
                with self.subTest(key=key, value=value), self.assertRaises((RuntimeError, FileNotFoundError)):
                    c.verify_request()
        self.assertFalse(c.destination.exists())

    def test_concrete_consumer_missing_or_unreviewed_is_fail_closed(self):
        c = self.case(); c.consumer.unlink()
        with self.assertRaises(FileNotFoundError): c.issue()
        self.assertFalse(c.destination.exists())

    def test_consumer_authorization_cannot_grant_chaining_resume_or_skip_kernel(self):
        c = self.case(); original = candidate.main_audit.full.read(c.paths['consumer_review'])
        for key, value in [('supports_origin_chaining', True), ('supports_resume', True),
                           ('supports_relocation', True), ('future_full_recursive_kernel_required', False),
                           ('issuer', {'path': candidate.ISSUER['path'], 'sha256': '0' * 64})]:
            put(c.paths['consumer_review'], {**original, key: value}); c.refresh_request()
            with self.subTest(key=key), self.assertRaises(RuntimeError): c.verify_request()

    def test_terminal_requires_collected_integer_zero_and_absent_group(self):
        c = self.case(); original = candidate.main_audit.full.read(c.paths['terminal'])
        for key, value in [('exit_code', False), ('exit_code', 1), ('child_group_absent', False),
                           ('status', 'running'), ('process_handle', '')]:
            put(c.paths['terminal'], {**original, key: value}); c.refresh_request()
            with self.subTest(key=key, value=value), self.assertRaises(RuntimeError): c.verify_request()

    def test_terminal_raw_evidence_is_anchored(self):
        c = self.case(); c.raw['outer_log'].write_text('changed')
        with self.assertRaises(RuntimeError): c.verify_request()

    def test_group_observation_binds_actual_kernel_leader_and_post_collection_time(self):
        c = self.case(); original = candidate.main_audit.full.read(c.observation_path)
        for key, value in [('leader_identity', {'pid': 1, 'pgrp': 1, 'start_ticks': 1}),
                           ('observed_utc', '2026-01-01T00:00:00Z'),
                           ('matching_leader_present', True), ('observed_group_members', [{'pid': 1}])]:
            put(c.observation_path, {**original, key: value})
            c.mutate('terminal', lambda row: row.update(child_group_observation=c.reference(c.observation_path)))
            with self.subTest(key=key), self.assertRaises(RuntimeError): c.verify_request()

    def test_bounded_acceptance_cannot_change_targets_count_or_scope(self):
        c = self.case(); original = candidate.main_audit.full.read(c.paths['acceptance'])
        for key, value in [('targets', ['FixtureA']), ('source_modules', 1722),
                           ('scope', 'all_future_extensions'), ('proof_acceptance', True)]:
            put(c.paths['acceptance'], {**original, key: value}); c.refresh_request()
            with self.subTest(key=key), self.assertRaises(RuntimeError): c.verify_request()

    def test_launch_resource_or_duplicate_option_rejected(self):
        c = self.case(); original = candidate.main_audit.full.read(c.paths['launch'])
        for argv in [c.argv + ['--audit-rss-gib', '4'], c.argv + ['--plan', str(c.main.plan_path)],
                     c.argv + ['--resume', 'true']]:
            put(c.paths['launch'], {**original, 'command_argv': argv}); c.refresh_request()
            with self.subTest(argv=argv), self.assertRaises(RuntimeError): c.verify_request()

    def test_saved_audit_must_reproduce_exactly(self):
        c = self.case(); c.mutate('audit', lambda row: row.update(usable_as_origin=True))
        # Reanchor downstream acceptance too: the live reconstruction is still
        # authoritative and the old read-only report cannot become an origin.
        c.mutate('acceptance', lambda row: row['bindings'].update(audit=c.reference(c.paths['audit'])))
        with self.assertRaises(RuntimeError): c.verify_request()

    def test_unknown_fields_duplicate_keys_and_nonfinite_values_rejected(self):
        c = self.case(); base = c.request_path.read_text().rstrip()
        for text in (base[:-1] + ',"resume":true}', base[:-1] + ',"schema":"duplicate"}',
                     base[:-1] + ',"n":NaN}', base[:-1] + ',"n":1e309}'):
            c.request_path.write_text(text); c.request_sha = sha(c.request_path)
            with self.subTest(text=text[-40:]), self.assertRaises(RuntimeError): c.verify_request()

    def test_changed_current_source_or_ultimate_object_is_rejected(self):
        c = self.case()
        source = Path(c.main.plan['modules']['FixtureC']['path'])
        source.write_text('changed current source')
        with self.assertRaises(RuntimeError): c.verify_request()

    def test_changed_partial_copy_lineage_is_rejected(self):
        c = self.case(); path = c.main.parent / 'copies/FixtureA.json'
        path.chmod(0o644); row = candidate.main_audit.full.read(path)
        row['original_compile_receipt']['receipt_sha256'] = '0' * 64; put(path, row)
        with self.assertRaises(RuntimeError): c.verify_request()

    def test_late_source_mutation_after_last_main_pass_is_rejected(self):
        c = self.case(); original = candidate.main_audit.verify_completed_main_extension
        calls = 0
        def changed(*args):
            nonlocal calls
            result = original(*args); calls += 1
            if calls == 2:
                Path(c.main.plan['modules']['FixtureC']['path']).write_text('changed after final Main audit')
            return result
        with patch.object(candidate.main_audit, 'verify_completed_main_extension', side_effect=changed), \
                patch.object(candidate, 'CONSUMER_SOURCE', c.consumer):
            with self.assertRaises(RuntimeError): candidate.verify_request(c.request_path, c.request_sha)

    def test_snapshot_or_module_map_tamper_rejected_even_with_new_certificate_hash(self):
        c = self.case(); c.issue(); path = c.destination / 'main-origin-certificate.json'
        row = candidate.main_audit.full.read(path)
        row['payload']['modules']['FixtureB']['ultimate_compile_receipt']['receipt_sha256'] = '0' * 64
        path.chmod(0o644); put(path, row)
        with self.assertRaises(RuntimeError): c.verify()

    def test_extra_snapshot_and_persistent_same_byte_source_replacement_rejected(self):
        c = self.case(); c.issue()
        (c.destination / 'snapshots/extra').write_text('unlisted')
        with self.assertRaises(RuntimeError): c.verify()
        (c.destination / 'snapshots/extra').unlink()
        source = Path(c.main.plan['modules']['FixtureC']['path'])
        content = source.read_bytes(); source.unlink(); source.write_bytes(content)
        with self.assertRaises(RuntimeError): c.verify()

    def test_destination_overlap_is_rejected_before_creation(self):
        c = self.case(); c.destination = c.main.build / 'certificate'
        with self.assertRaises(RuntimeError): c.issue()
        self.assertFalse(c.destination.exists())

    def test_mutation_during_snapshot_copy_prevents_terminal_certificate(self):
        c = self.case(); original = candidate.main_audit.full.copy_checked
        mutated = False
        def copied(source, destination, expected):
            nonlocal mutated
            original(source, destination, expected)
            if not mutated:
                mutated = True
                Path(c.main.plan['modules']['FixtureC']['path']).write_text('changed during certificate copy')
        with patch.object(candidate.main_audit.full, 'copy_checked', side_effect=copied):
            with self.assertRaises(RuntimeError): c.issue()
        self.assertTrue(c.destination.exists())
        self.assertFalse((c.destination / 'main-origin-certificate.json').exists())

    def test_empty_extra_directory_and_hardlinked_snapshot_are_rejected(self):
        c = self.case(); c.issue()
        (c.destination / 'extra-empty').mkdir()
        with self.assertRaises(RuntimeError): c.verify()
        (c.destination / 'extra-empty').rmdir()
        snapshot = next((c.destination / 'snapshots').iterdir())
        (self.base / 'extra-hardlink').hardlink_to(snapshot)
        with self.assertRaises(RuntimeError): c.verify()

    def test_old_origin_gates_reject_new_certificate(self):
        c = self.case(); result = c.issue(); path = Path(result['certificate'])
        with readonly():
            with self.assertRaises(RuntimeError):
                candidate.main_audit.full.verify_origin(path, result['certificate_sha256'], c.main.prefix, c.main.anchors[1])
            with self.assertRaises(RuntimeError):
                candidate.main_audit.partial.verify_origin(path, result['certificate_sha256'], c.main.prefix)

    def test_persistent_mutation_after_complete_validation_never_returns_new_anchor(self):
        c = self.case(); original = candidate.verify_certificate; observed = {}
        def changed(path, expected):
            verified = original(path, expected)
            observed['verified'] = expected
            row = candidate.main_audit.full.read(path)
            row['reuse_scope'] = 'UNVERIFIED MUTATED CERTIFICATE'
            path.chmod(0o644); put(path, row)
            observed['changed'] = sha(path)
            return verified
        with patch.object(candidate, 'verify_certificate', side_effect=changed):
            with self.assertRaisesRegex(RuntimeError, 'changed after complete validation'): c.issue()
        self.assertNotEqual(observed['verified'], observed['changed'])

    def test_same_byte_replacement_after_validation_rejects_identity_change(self):
        c = self.case(); original = candidate.verify_certificate; observed = {}
        def replaced(path, expected):
            verified = original(path, expected)
            replacement = c.base / 'replacement-certificate'
            replacement.write_bytes(path.read_bytes()); replacement.chmod(0o444)
            replacement.replace(path)
            observed['same_hash'] = sha(path) == expected
            return verified
        with patch.object(candidate, 'verify_certificate', side_effect=replaced):
            with self.assertRaisesRegex(RuntimeError, 'identity after validation'): c.issue()
        self.assertTrue(observed['same_hash'])

    def test_terminal_certificate_external_hardlink_rejected(self):
        c = self.case(); issued = c.issue(); path = Path(issued['certificate'])
        (self.base / 'outside-certificate-hardlink').hardlink_to(path)
        self.assertEqual(path.stat().st_nlink, 2)
        with self.assertRaisesRegex(RuntimeError, 'single-link regular file'): c.verify(issued['certificate_sha256'])

    def test_terminal_certificate_late_hardlink_rejected_by_issuer(self):
        c = self.case(); original = candidate.verify_certificate
        def linked(path, expected):
            verified = original(path, expected)
            (self.base / 'late-hardlink').hardlink_to(path)
            return verified
        with patch.object(candidate, 'verify_certificate', side_effect=linked):
            with self.assertRaisesRegex(RuntimeError, 'single-link regular file'): c.issue()

    def test_terminal_certificate_regular_file_guard_precedes_hash_read(self):
        c = self.case(); c.destination.mkdir()
        path = c.destination / 'main-origin-certificate.json'
        os.mkfifo(path)
        with patch.object(candidate, 'CONSUMER_SOURCE', c.consumer), readonly():
            with self.assertRaisesRegex(RuntimeError, 'single-link regular file'):
                candidate.verify_certificate(path, '0' * 64)

    def test_final_validator_guard_catches_terminal_link_added_after_inventory(self):
        c = self.case(); issued = c.issue(); path = Path(issued['certificate'])
        original = candidate.code_guard; calls = 0
        def late_link():
            nonlocal calls
            original(); calls += 1
            # Top-level entry, verify_request entry/final, top-level final.
            if calls == 4:
                (self.base / 'after-inventory-hardlink').hardlink_to(path)
        with patch.object(candidate, 'code_guard', side_effect=late_link), \
                patch.object(candidate, 'CONSUMER_SOURCE', c.consumer):
            with self.assertRaisesRegex(RuntimeError, 'single-link regular file'):
                candidate.verify_certificate(path, issued['certificate_sha256'])
        self.assertEqual(calls, 4)

    def test_issuer_only_returns_complete_verifiers_validated_anchor(self):
        c = self.case(); original = candidate.verify_certificate; observed = {}
        def recorded(path, expected):
            result = original(path, expected)
            observed['sha256'] = result['certificate_sha256']
            observed['identity'] = result['certificate_identity']
            return result
        with patch.object(candidate, 'verify_certificate', side_effect=recorded):
            issued = c.issue()
        self.assertEqual(issued['certificate_sha256'], observed['sha256'])
        self.assertEqual(candidate.exclusive_file_identity(Path(issued['certificate'])), observed['identity'])

    def test_v2_request_schema_cannot_enter_v3_issuer(self):
        c = self.case(); row = copy.deepcopy(c.spec)
        row['schema'] = 'rocq_main_origin_certificate_request_v2'
        put(c.request_path, row); c.request_sha = sha(c.request_path)
        with self.assertRaises(RuntimeError): c.issue()
        self.assertFalse(c.destination.exists())

    def test_v5_verified_tag_and_rejection_of_v2_certificate_schema(self):
        c = self.case(); issued = c.issue()
        verified = c.verify(issued['certificate_sha256'])
        self.assertEqual(verified['schema'], 'verified_main_origin_certificate_v5')
        self.assertEqual(verified['usable_only_by']['path'], str(c.consumer))
        path = Path(issued['certificate']); row = candidate.main_audit.full.read(path)
        self.assertEqual(row['schema'], 'rocq_main_origin_certificate_v5')
        row['schema'] = 'rocq_main_origin_certificate_v2'; path.chmod(0o644); put(path, row)
        with self.assertRaises(RuntimeError): c.verify(sha(path))

    def test_old_consumer_filename_rejected_even_with_coherent_fake_review(self):
        c = self.case(); old_consumer = self.base / 'rocq_extend_main_certified_v1.py'
        old_consumer.write_bytes(c.consumer.read_bytes())
        c.paths['consumer_source'] = old_consumer
        c.mutate('consumer_review', lambda row: row.update(consumer=c.reference(old_consumer)))
        with self.assertRaisesRegex(RuntimeError, 'separately named concrete consumer'): c.issue()
        self.assertFalse(c.destination.exists())

if __name__ == '__main__':
    unittest.main()
