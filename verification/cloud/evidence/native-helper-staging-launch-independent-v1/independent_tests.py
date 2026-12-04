"""Independent guarded fixtures for the frozen, nonlaunchable staging builder."""
import sys
sys.dont_write_bytecode = True
import ast
import copy
import hashlib
import json
import math
import re
from pathlib import Path, PurePosixPath
import types
import unittest
from unittest.mock import patch
import subprocess
import fcntl
import io
import os
import socket

BASE = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
PINS = {
    'test_native_helper_staging_plan_builder_v1.py': '4077f8d4d1a27802bfbeeb4fc1155f5d993cc25c15ab3afa7bfe2465fb8bb94f',
    'native_helper_staging_plan_builder_v1.py': 'c47a1cb1d9540b27951aa55330c7056d1547a5e5da8e1d46f577bf74f68f700d',
    'native_followon_protocol_v1.py': 'f6ae07ce209123cdcf7daf26965cd8810f33b6d4694a730616f7d65e9b20f73c',
    'native_helper_stage_contract_v1.py': '84559942a3000d2c50d71c43147222d889b50e62601bfd291e2a104b894d7575',
    'build_native_lean_core.py': 'f858d008d70dd93310332ecf31040f1ac9b18c3e8d22e1cbef8e898c65c4af88',
    'native-helper-staging-plan-builder-source-anchors-v1.json': 'cd6eac81904b00db441315dc27a9189d8bb390f6cf495dee1eec6adabd9e264c',
    'native-helper-staging-launch-candidate-v1.json': 'bee410fc5952027485116ff3ea8f0da8b4b066d78fc5eb85075067aec39d5b44',
    'evidence/native-conleche-actual-review-v2/actual-audit.json': 'dc47974c33cfb44251816e1a193ebdce24bf6e436cad4f1021fd2e40c06a5af0',
    'stage_native_helpers_v1.py': 'f5c3ae6baec932ac9267f65f4cb92524c718feddab701cb9cacb1a1b1d04228e',
    'prepare_native_helper_stage_v1.py': '1af08e7ca9cb4aeefad334a3a22a33f39164f732d6b2c1d6a7f4ad98e4e5aa08',
    'review_native_helper_stage_v1.py': 'a9595dd05fd76c43429ec9d9e8bafb5293abf4bcfa17b708e97a319b3be9bd22',
}
BUFFERS = {}
for name, sha in PINS.items():
    raw = (BASE / name).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == sha, name
    BUFFERS[str(BASE / name)] = raw

GUARDS = ('builtins.open', 'io.open', 'os.open', 'os.stat', 'os.lstat', 'os.scandir',
    'os.listdir', 'os.walk', 'os.readlink', 'os.mkdir', 'os.makedirs', 'os.remove',
    'os.unlink', 'os.rename', 'os.replace', 'os.rmdir', 'os.chdir', 'os.symlink', 'os.link',
    'subprocess.Popen', 'subprocess.run', 'subprocess.call', 'subprocess.check_call',
    'subprocess.check_output', 'os.system', 'os.fork', 'os.forkpty', 'os.posix_spawn',
    'os.posix_spawnp', 'os.kill', 'os.killpg', 'os.waitpid', 'os.execv', 'os.execve',
    'fcntl.flock', 'fcntl.lockf', 'socket.socket', 'socket.create_connection')


def blocked(*args, **kwargs):
    raise AssertionError('real operation forbidden')


def retained(path):
    assert str(path) in BUFFERS, str(path)
    return BUFFERS[str(path)]


T = types.ModuleType('retained_author_fixture')
T.__file__ = str(BASE / 'test_native_helper_staging_plan_builder_v1.py')
sys.modules[T.__name__] = T
guards = [patch(name, side_effect=blocked) for name in GUARDS]
for guard in guards: guard.start()
try:
    with patch.object(Path, 'read_bytes', retained), patch.object(Path, 'resolve', lambda p: p):
        exec(compile(BUFFERS[T.__file__], T.__file__, 'exec'), T.__dict__)
finally:
    for guard in reversed(guards): guard.stop()
B = T.B


class Independent(unittest.TestCase):
    def setUp(self):
        self.guards = [patch(name, side_effect=blocked) for name in GUARDS]
        for guard in self.guards: guard.start()
        self.addCleanup(lambda: [guard.stop() for guard in reversed(self.guards)])

    def rejected(self, call):
        with self.assertRaises((ValueError, TypeError, KeyError)):
            call()

    def audit_edit(self, change):
        controls, configs, audits = T.fixture()
        value = json.loads(audits['conagua']['raw'])
        change(value)
        raw = json.dumps(value).encode()
        audits['conagua']['raw'] = raw
        audits['conagua']['descriptor']['sha256'] = hashlib.sha256(raw).hexdigest()
        return controls, configs, audits

    def test_exact_frozen_candidate_and_all_unresolved_bindings(self):
        self.assertEqual(B.candidate(), json.loads(BUFFERS[str(BASE / 'native-helper-staging-launch-candidate-v1.json')]))
        c = B.candidate()
        for name in ('git', 'git_core', 'shell'): self.assertIsNone(c['planned_controls'][name]['sha256'])
        for item in c['origin_git_configs'].values(): self.assertIsNone(item['sha256'])
        for field in ('execution_authorization', 'resource_caps_approved', 'launchable', 'proof_acceptance', 'full_port_complete'):
            self.assertIs(c[field], False)

    def test_literal_targets_and_new_source_digests_independent_of_schema_injection(self):
        self.assertEqual(B.TARGETS, T.contract_data['TARGETS'])
        for name in T.contract_data['NEW_FILES']:
            self.assertEqual(B.METADATA_INPUTS[str(BASE / name)], hashlib.sha256(BUFFERS[str(BASE / name)]).hexdigest())
        for name, sha in T.contract_data['FROZEN'].items():
            self.assertEqual(B.METADATA_INPUTS[str(BASE / name)], sha)
        self.assertEqual(len(B.METADATA_INPUTS), 18)

    def test_complete_plan_exact_contract_argv_for_boundary_ids(self):
        for run_id in ('a', 'a' * 96, 'r_2-z'):
            bundle = B.assemble(run_id, *T.fixture())
            self.assertEqual(bundle['runner_argv'], T.SCHEMA['runner_argv'](bundle['plan'], bundle['plan_path'], bundle['plan_sha256']))
            T.SCHEMA['validate_plan'](bundle['plan'], bundle['plan_path'], bundle['plan_sha256'])
            self.assertEqual(bundle['runner_argv'][-8:], [B.PYTHON['path'], '-I', '-B', B.CLOUD + '/stage_native_helpers_v1.py', '--plan', bundle['plan_path'], '--plan-sha256', bundle['plan_sha256']])
            self.assertEqual(bundle['completed_stage_auditor'], B.AUDITOR_V2)
            self.assertIsNone(bundle['completed_stage_audit_argv'])

    def test_duplicate_json_and_nonfinite_reports_rejected(self):
        for raw in (b'{"schema":1,"schema":2}', b'{"value":NaN}', b'{"value":Infinity}'):
            controls, configs, audits = T.fixture()
            audits['conagua']['raw'] = raw
            audits['conagua']['descriptor']['sha256'] = hashlib.sha256(raw).hexdigest()
            self.rejected(lambda: B.assemble('synthetic', controls, configs, audits))

    def test_primitive_receipt_digest_and_scope_rejections(self):
        changes = ({'receipt_sha256': True}, {'receipt_sha256': 'F' * 64},
                   {'proof_acceptance': 0}, {'full_port_complete': 0}, {'warning_review_complete': 1},
                   {'exact_default_targets': []}, {'receipt': B.PROOF + '/native-core-jobs-v1/conagua/r//receipt.json'},
                   {'receipt': B.PROOF + '/native-core-jobs-v1/conagua/r/../receipt.json'})
        for change in changes:
            with self.subTest(change=change):
                fixture = self.audit_edit(lambda value: value.update(change))
                self.rejected(lambda: B.assemble('synthetic', *fixture))

    def test_audit_input_overlap_and_contradictory_control_collision_rejected(self):
        paths = (B.locations('synthetic')['plan'], B.locations('synthetic')['run'],
                 B.locations('synthetic')['run'] + '/child', B.locations('synthetic')['evidence'] + '/receipt.json',
                 B.CLOUD + '/stage_native_helpers_v1.py', B.CONTROL_PATHS['git'])
        for path in paths:
            controls, configs, audits = T.fixture()
            audits['conagua']['descriptor']['path'] = path
            self.rejected(lambda: B.assemble('synthetic', controls, configs, audits))

    def test_no_terminal_placeholder_or_descriptor_shape_bypass(self):
        for change in (None, [], {'path': '/tmp/file', 'sha256': 'f' * 64, 'launchable': True}):
            controls, configs, audits = T.fixture()
            audits['conagua']['descriptor'] = change
            self.rejected(lambda: B.assemble('synthetic', controls, configs, audits))
        controls, configs, audits = T.fixture()
        audits['conagua']['raw'] = bytearray(audits['conagua']['raw'])
        self.rejected(lambda: B.assemble('synthetic', controls, configs, audits))

    def test_output_mutation_does_not_change_bound_bytes_or_future_result(self):
        bundle = B.assemble('synthetic', *T.fixture())
        before = bytes(bundle['plan_bytes'])
        bundle['plan']['controls']['git']['sha256'] = '0' * 64
        bundle['default_terminals']['conagua']['sha256'] = '0' * 64
        bundle['completed_stage_auditor']['sha256'] = '0' * 64
        self.assertEqual(bundle['plan_bytes'], before)
        fresh = B.assemble('synthetic', *T.fixture())
        self.assertEqual(fresh['plan_bytes'], before)
        self.assertEqual(fresh['completed_stage_auditor'], B.AUDITOR_V2)


if __name__ == '__main__':
    unittest.main(verbosity=2)
