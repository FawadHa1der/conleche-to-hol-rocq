"""Isolated archival fixtures only; no actual native path, process or proof lock."""
import sys
sys.dont_write_bytecode = True
import contextlib
import importlib.util
import json
import os
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import patch

SOURCE = Path(__file__).with_name('preserve_native_conagua_v1.py')
spec = importlib.util.spec_from_file_location('preserver_fixture', SOURCE)
p = importlib.util.module_from_spec(spec)
spec.loader.exec_module(p)


class ArchiveTests(unittest.TestCase):
    def setUp(self):
        self.stack = contextlib.ExitStack()
        self.addCleanup(self.stack.close)
        self.tmp = Path(self.stack.enter_context(tempfile.TemporaryDirectory()))
        self.cloud = self.tmp/'repo/verification/cloud'; (self.cloud/'evidence').mkdir(parents=True)
        self.project = self.tmp/'native/project'; self.output = self.tmp/'native/output'; self.attempt = self.tmp/'native/attempt'
        for root in (self.project, self.output, self.attempt):
            root.mkdir(parents=True)
        self.launch = self.cloud/'launch.json'; self.auditor = self.cloud/'auditor.py'; self.auditor.write_text('fake auditor bytes')
        for name, value in {'CLOUD': self.cloud, 'PROJECT': self.project, 'OUTPUT': self.output,
                            'ATTEMPT': self.attempt, 'LAUNCH': self.launch, 'AUDITOR': self.auditor,
                            'AUDITOR_SHA': p.sha(self.auditor), 'FIXED_CONTROLS': {}}.items():
            self.stack.enter_context(patch.object(p, name, value))
        self.stack.enter_context(patch('subprocess.Popen', side_effect=AssertionError('process forbidden')))
        self.stack.enter_context(patch('os.system', side_effect=AssertionError('process forbidden')))
        self.stack.enter_context(patch('fcntl.flock', side_effect=AssertionError('lock forbidden')))
        original_open = Path.open
        def guarded_open(path, *args, **kwargs):
            # Root-source digest and temporary synthetic files are the only byte reads.
            if not path.is_relative_to(self.tmp) and path != SOURCE:
                raise AssertionError('nonfixture path access: ' + str(path))
            return original_open(path, *args, **kwargs)
        self.stack.enter_context(patch.object(Path, 'open', guarded_open))
        self.make_fixture()

    def save(self, path, row):
        path.write_text(json.dumps(row, sort_keys=True)+'\n')
        return {'path': str(path), 'sha256': p.sha(path)}

    def ref(self, key, row):
        old = self.refs[key]
        self.refs[key] = self.save(Path(old['path']), row)

    def make_fixture(self):
        (self.project/'source.lean').write_text('def x := 1')
        (self.project/'artifact.olean').write_bytes(b'fake native artifact')
        (self.project/'.git').mkdir(); (self.project/'.git/config').write_text('TOKEN_VALUE_MUST_NOT_BE_ARCHIVED')
        (self.output/'build.log').write_text('fake build')
        (self.output/'freshness.log').write_text('fake freshness')
        (self.attempt/'command.log').write_text('fake command')
        leader = {'pid': 123, 'ppid': 100, 'pgrp': 123, 'start_ticks': 456}
        artifacts = self.save(self.output/'artifacts.json', {'files': {}})
        phase = self.save(self.output/'phase.json', {'phase': 'conagua',
            'status': 'default_build_passed_not_port_accepted', 'artifact_inventory_sha256': artifacts['sha256'],
            'commands': [{'log': name, 'log_sha256': p.sha(self.output/name)} for name in ('build.log', 'freshness.log')], **p.FLAGS})
        receipt = self.save(self.attempt/'receipt.json', {'status': 'command_passed_not_proof_accepted',
            'exit_code': 0, 'failure': None, 'leader': leader, 'inputs': {},
            'evidence_files': {'command.log': p.sha(self.attempt/'command.log')},
            'outputs': {phase['path']: phase['sha256'], artifacts['path']: artifacts['sha256']}, **p.FLAGS})
        plan = self.save(self.cloud/'plan.json', {'synthetic': True})
        review = self.save(self.cloud/'review.json', {'synthetic': True})
        launch = self.save(self.launch, {'command_argv': ['fake-native-worker'], 'original_plan': plan,
            'source_review': review, 'review_refs': {}, 'command_inputs_sha256': {}})
        self.stack.enter_context(patch.object(p, 'LAUNCH_SHA', launch['sha256']))
        outer_log = self.cloud/'outer.log'; outer_log.write_text('fake outer log')
        outcome = {'outer_exit_code': 0, 'finished_utc': '2026-12-04T10:00:00Z',
                   'command_argv': ['fake-native-worker'], 'outer_log': str(outer_log)}
        report = {'schema': 'native_conagua_completed_phase_audit_v1',
            'status': 'completed_build_integrity_verified_no_warnings', 'review_script_sha256': p.AUDITOR_SHA,
            'receipt': receipt['path'], 'receipt_sha256': receipt['sha256'], 'phase_sha256': phase['sha256'],
            'artifacts_sha256': artifacts['sha256'], **p.FLAGS}
        audit = self.save(self.cloud/'audit.json', report)
        self.refs = {
            'receipt': receipt, 'phase': phase, 'artifacts': artifacts, 'strict_audit': audit,
            'outer_log': {'path': str(outer_log), 'sha256': p.sha(outer_log)},
            'outer_outcome': self.save(self.cloud/'outcome.json', outcome),
            'outer_collection': self.save(self.cloud/'collection.json', {'arguments': {'session_id': 2970},
                'tool_result': {'exit_code': 0, 'output': json.dumps(outcome)}}),
            'strict_audit_collection': self.save(self.cloud/'audit-collection.json',
                {'tool_result': {'exit_code': 0, 'output': json.dumps(audit)}}),
            'preflight': self.save(self.cloud/'preflight.json', {'command_argv': ['fake-native-worker']}),
            'group_absence': self.save(self.cloud/'absence.json', {'schema': 'native_conagua_post_terminal_group_absence_v1',
                'receipt': receipt, 'leader': leader, 'started_utc': '2026-12-04T10:01:00Z',
                'finished_utc': '2026-12-04T10:02:00Z', 'members': [], 'errors': [], 'observations': [], 'disappeared': []})}
        self.request = {'schema': 'native_conagua_terminal_preservation_request_v1',
            'authorization': 'root_authorized_readonly_after_collected_terminal_group_absent_and_strict_audit',
            'preserver_sha256': p.sha(SOURCE), 'references': self.refs, 'extra_controls': {},
            'output_directory': str(self.cloud/'evidence/native-conagua-default-actual-preservation-v1'), **p.FLAGS}

    def run_fixture(self):
        ref = self.save(self.cloud/'request.json', self.request)
        return p.run(Path(ref['path']), ref['sha256'])

    def test_complete_roundtrip_git_exclusion_and_no_resume(self):
        ref = self.run_fixture(); record = p.read(ref['path'])
        self.assertFalse(record['byte_complete_Git_archive_claimed'])
        self.assertEqual(record['git_metadata_nodes_hashed_not_copied'], 2)
        before = p.read(record['inventory_before']['path']); after = p.read(record['inventory_after']['path'])
        self.assertEqual(before, after)
        with tarfile.open(record['archive']['path'], 'r:gz') as tar:
            for member in tar:
                self.assertNotIn('.git', Path(member.name).parts)
                if member.isfile():
                    self.assertNotIn(b'TOKEN_VALUE_MUST_NOT_BE_ARCHIVED', tar.extractfile(member).read())
        with self.assertRaisesRegex(ValueError, 'no resume'):
            self.run_fixture()

    def test_missing_authorization_refuses_before_tree_read(self):
        self.request['authorization'] = 'active'
        with patch.object(p, 'inventory', side_effect=AssertionError('tree read too early')):
            with self.assertRaisesRegex(ValueError, 'post-terminal'):
                self.run_fixture()

    def test_unanchored_spec_refuses(self):
        with self.assertRaises(ValueError):
            p.run(self.cloud/'missing', None)

    def test_nonzero_outer_exit_refuses(self):
        row = p.read(self.refs['outer_collection']['path']); row['tool_result']['exit_code'] = 1
        self.ref('outer_collection', row)
        with self.assertRaisesRegex(ValueError, 'terminal success'):
            self.run_fixture()

    def test_wrong_session_refuses(self):
        row = p.read(self.refs['outer_collection']['path']); row['arguments']['session_id'] = 1
        self.ref('outer_collection', row)
        with self.assertRaises(ValueError):
            self.run_fixture()

    def test_group_observation_refuses(self):
        row = p.read(self.refs['group_absence']['path']); row['observations'] = [{'pgrp': 123}]
        self.ref('group_absence', row)
        with self.assertRaisesRegex(ValueError, 'group member'):
            self.run_fixture()

    def test_timezone_order_checked(self):
        row = p.read(self.refs['group_absence']['path']); row['started_utc'] = '2026-12-04T11:01:00+02:00'
        self.ref('group_absence', row)
        with self.assertRaisesRegex(ValueError, 'post-terminal group'):
            self.run_fixture()

    def test_audit_collection_wrong_anchor_refuses(self):
        row = p.read(self.refs['strict_audit_collection']['path'])
        row['tool_result']['output'] = json.dumps({**self.refs['strict_audit'], 'sha256': '0'*64})
        self.ref('strict_audit_collection', row)
        with self.assertRaisesRegex(ValueError, 'audit collection'):
            self.run_fixture()

    def test_changed_raw_log_refuses(self):
        (self.attempt/'command.log').write_text('modified')
        with self.assertRaisesRegex(ValueError, 'raw receipt'):
            self.run_fixture()

    def test_unlisted_attempt_file_refuses(self):
        (self.attempt/'unlisted').write_text('x')
        with self.assertRaisesRegex(ValueError, 'unlisted attempt'):
            self.run_fixture()

    def test_changed_worker_log_refuses(self):
        (self.output/'build.log').write_text('modified')
        with self.assertRaisesRegex(ValueError, 'worker log'):
            self.run_fixture()

    def test_external_tree_alias_refuses(self):
        outside = self.tmp/'outside'; outside.write_text('x')
        (self.project/'alias').symlink_to(outside)
        with self.assertRaisesRegex(ValueError, 'alias escapes'):
            self.run_fixture()

    def test_internal_alias_and_hardlink_roundtrip(self):
        (self.project/'alias').symlink_to('source.lean')
        (self.project/'hardlink').hardlink_to(self.project/'source.lean')
        self.assertTrue(self.run_fixture())

    def test_special_node_refuses_without_open(self):
        os.mkfifo(self.project/'fifo')
        with self.assertRaisesRegex(ValueError, 'special node'):
            self.run_fixture()

    def test_late_original_mutation_refuses(self):
        original = p.readback
        def changed(*args):
            out = original(*args); (self.project/'source.lean').write_text('changed after archive'); return out
        with patch.object(p, 'readback', changed):
            with self.assertRaisesRegex(ValueError, 'identities changed'):
                self.run_fixture()

    def test_late_new_entry_refuses(self):
        original = p.readback
        def changed(*args):
            out = original(*args); (self.project/'new').write_text('late'); return out
        with patch.object(p, 'readback', changed):
            with self.assertRaisesRegex(ValueError, 'identities changed'):
                self.run_fixture()

    def test_split_stream_roundtrip_and_unchanged_original(self):
        target = self.tmp/'archive'; target.write_bytes(bytes(range(256))*20)
        before = p.identity(target)
        ref = p.split_archive(target, limit=1024)
        record = p.read(ref['path'])
        self.assertEqual(len(record['parts_in_concatenation_order']), 5)
        self.assertEqual(record['concatenation_sha256'], p.sha(target))
        self.assertEqual(p.identity(target), before)

    def test_large_archive_split_keeps_original_and_specific_ignore(self):
        with patch.object(p, 'SPLIT_THRESHOLD', 1):
            ref = self.run_fixture()
        record = p.read(ref['path'])
        self.assertIsNotNone(record['transport_parts'])
        self.assertTrue(Path(record['archive']['path']).is_file())
        self.assertEqual((Path(ref['path']).parent/'.gitignore').read_text(), '/whole-native-generation.tar.gz\n')


if __name__ == '__main__':
    unittest.main()
