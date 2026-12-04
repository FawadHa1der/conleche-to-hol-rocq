"""Frozen V1 counterexamples on temporary synthetic trees only; no actual archive."""
import sys
sys.dont_write_bytecode = True
import copy
import hashlib
import importlib.util
import io
import json
import math
import os
from pathlib import Path
import socket
import subprocess
import fcntl
import tarfile
import types
import unittest
from unittest.mock import patch

BASE = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
SOURCE = BASE / 'preserve_native_conagua_v1.py'
TEST = BASE / 'test_preserve_native_conagua_v1.py'
SOURCE_SHA = '1dca6fd610a85830c81c3ab39950005487258c8d1a5d4b317bf1be877770fa7f'
TEST_SHA = '5ed7b4adbbb0b2492d987cdea7fa078b00df1bfcfd94e0e4c6386028d20f23f3'
source_raw, test_raw = SOURCE.read_bytes(), TEST.read_bytes()
assert hashlib.sha256(source_raw).hexdigest() == SOURCE_SHA
assert hashlib.sha256(test_raw).hexdigest() == TEST_SHA
T = types.ModuleType('independent_preserver_fixture')
T.__file__ = str(TEST)
sys.modules[T.__name__] = T
exec(compile(test_raw, str(TEST), 'exec'), T.__dict__)
p = T.p
RESULTS = []


class Counterexamples(T.ArchiveTests):
    def setUp(self):
        super().setUp()
        for name in ('subprocess.run', 'subprocess.call', 'subprocess.check_call', 'subprocess.check_output',
                     'os.fork', 'os.forkpty', 'os.posix_spawn', 'os.posix_spawnp', 'os.execv', 'os.execve',
                     'os.kill', 'os.killpg', 'os.waitpid', 'fcntl.lockf', 'socket.socket', 'socket.create_connection'):
            self.stack.enter_context(patch(name, side_effect=AssertionError('real process/network/lock forbidden')))
        # The source and this temporary fixture are the only readable byte paths.
        import builtins
        original_open, original_io_open = builtins.open, io.open
        def guard(original):
            def opened(file, *args, **kwargs):
                if not isinstance(file, int):
                    path = Path(file)
                    assert path.is_relative_to(self.tmp) or path == SOURCE, 'nonfixture byte read'
                return original(file, *args, **kwargs)
            return opened
        self.stack.enter_context(patch('builtins.open', guard(original_open)))
        self.stack.enter_context(patch('io.open', guard(original_io_open)))

    def observed(self, name, **values):
        RESULTS.append({'case': name, 'undesired_behavior_reproduced': True, **values})

    def test_peer_git_payload_hardlink_is_archived(self):
        (self.project / 'leaked-config').hardlink_to(self.project / '.git/config')
        result = p.read(self.run_fixture()['path'])
        with tarfile.open(result['archive']['path'], 'r:gz') as tar:
            raw = tar.extractfile('native/source-and-build/leaked-config').read()
        self.assertIn(b'TOKEN_VALUE_MUST_NOT_BE_ARCHIVED', raw)
        self.observed('non_git_hardlink_to_git_config_copied', archive_claimed_complete=True)

    def test_peer_external_hardlink_not_rejected(self):
        outside = self.tmp / 'outside-owner'
        outside.write_bytes(b'synthetic external bytes')
        (self.project / 'external-hardlink').hardlink_to(outside)
        result = p.read(self.run_fixture()['path'])
        before = p.read(result['inventory_before']['path'])
        entry = before['entries']['native/source-and-build/external-hardlink']
        self.assertEqual(entry['nlink'], 2)
        self.assertFalse(any(row['original_path'] == str(outside) for row in before['entries'].values()))
        self.observed('external_hardlink_owner_omitted', preserved_link_count=2)

    def test_peer_non_git_alias_targets_excluded_git_payload(self):
        (self.project / 'required-artifact-alias').symlink_to('.git/config')
        result = p.read(self.run_fixture()['path'])
        with tarfile.open(result['archive']['path'], 'r:gz') as tar:
            names = tar.getnames()
            member = tar.getmember('native/source-and-build/required-artifact-alias')
            self.assertTrue(member.issym())
            self.assertEqual(member.linkname, '.git/config')
            self.assertNotIn('native/source-and-build/.git/config', names)
        self.observed('non_git_alias_to_excluded_git_target_accepted', archived_alias_target_payload_absent=True)

    def test_peer_readback_accepts_false_hardlink_relation(self):
        (self.project / 'zz-independent').write_bytes((self.project / 'source.lean').read_bytes())
        self.assertNotEqual((self.project / 'zz-independent').stat().st_ino,
                            (self.project / 'source.lean').stat().st_ino)
        original = tarfile.TarFile.gettarinfo
        def changed(tar, name=None, arcname=None, fileobj=None):
            info = original(tar, name, arcname, fileobj)
            if arcname == 'native/source-and-build/zz-independent':
                info.type = tarfile.LNKTYPE
                info.size = 0
                info.linkname = 'native/source-and-build/source.lean'
            return info
        with patch.object(tarfile.TarFile, 'gettarinfo', changed):
            result = p.read(self.run_fixture()['path'])
        with tarfile.open(result['archive']['path'], 'r:gz') as tar:
            self.assertTrue(tar.getmember('native/source-and-build/zz-independent').islnk())
        self.observed('equal_bytes_false_hardlink_relation_passes_readback', separate_original_inodes_merged_in_archive=True)

    def test_peer_output_ancestor_alias_writes_inside_original_before_failure(self):
        evidence = self.cloud / 'evidence'
        evidence.rmdir()
        evidence.symlink_to(self.project, target_is_directory=True)
        with self.assertRaises(ValueError):
            self.run_fixture()
        created = self.project / 'native-conagua-default-actual-preservation-v1'
        self.assertTrue((created / 'whole-native-generation.tar.gz').is_file())
        self.assertTrue((created / 'inventory-before.json').is_file())
        self.observed('output_ancestor_alias_modified_original_before_rejection', original_tree_modified=True)

    def test_peer_input_root_directory_alias_accepted(self):
        alias = self.tmp / 'input-alias'
        alias.symlink_to(self.tmp / 'native', target_is_directory=True)
        with patch.object(p, 'PROJECT', alias / 'project'):
            result = p.read(self.run_fixture()['path'])
        before = p.read(result['inventory_before']['path'])
        self.assertEqual(before['ancestor_bindings'][str(alias)]['kind'], 'symlink')
        self.observed('input_root_ancestor_alias_accepted', alias_boundary_not_rejected=True)

    def test_peer_post_readback_archive_corruption_accepted(self):
        original = p.readback
        def corrupt(path, *args):
            answer = original(path, *args)
            path.write_bytes(b'NOT A GZIP OR TAR ARCHIVE')
            return answer
        with patch.object(p, 'readback', corrupt):
            result = p.read(self.run_fixture()['path'])
        self.assertEqual(Path(result['archive']['path']).read_bytes(), b'NOT A GZIP OR TAR ARCHIVE')
        self.assertEqual(result['status'], 'complete_archive_readback_and_original_inventory_equality_verified')
        self.observed('archive_bytes_changed_after_readback_published', published_hash_describes_unreadback_bytes=True)

    def test_peer_embedded_inventory_sidecar_mutation_accepted(self):
        original = p.readback
        def corrupt(path, before, before_ref):
            answer = original(path, before, before_ref)
            target = Path(before_ref['path'])
            target.chmod(0o644)
            target.write_text('{}\n')
            return answer
        with patch.object(p, 'readback', corrupt):
            result = p.read(self.run_fixture()['path'])
        self.assertNotEqual(p.sha(result['inventory_before']['path']), result['inventory_before']['sha256'])
        self.observed('published_inventory_anchor_stale', reference_hash_does_not_match_file=True)

    def test_peer_malformed_scan_identity_accepted(self):
        scan = p.read(self.refs['group_absence']['path'])
        scan['observations'] = [{'pgrp': '123'}]
        scan['disappeared'] = [False, {'not': 'a pid'}]
        self.ref('group_absence', scan)
        self.assertTrue(self.run_fixture())
        self.observed('group_scan_missing_pid_start_ticks_and_string_pgrp_accepted', group_absence_not_structurally_validated=True)

    def test_peer_raw_stat_group_contradiction_accepted(self):
        fields = ['S', '100', '123'] + ['0'] * 17
        fields[19] = '456'
        scan = p.read(self.refs['group_absence']['path'])
        scan['observations'] = [{'pid': 123, 'pgrp': 999, 'start_ticks': 456, 'state': 'S',
                                 'raw_stat': '123 (synthetic) ' + ' '.join(fields)}]
        self.ref('group_absence', scan)
        self.assertTrue(self.run_fixture())
        self.observed('raw_stat_owned_group_disagrees_with_checked_pgrp', actual_raw_group_is_leader_group=True)

    def test_peer_outer_wrong_schema_scope_and_bool_exit_accepted(self):
        outcome = p.read(self.refs['outer_outcome']['path'])
        outcome.update(schema='WRONG_SCHEMA', outer_exit_code=False, proof_acceptance=True, full_port_complete=True)
        self.ref('outer_outcome', outcome)
        collection = p.read(self.refs['outer_collection']['path'])
        collection['tool_result']['output'] = json.dumps(outcome)
        self.ref('outer_collection', collection)
        self.assertTrue(self.run_fixture())
        self.observed('outer_schema_scope_and_nonprimitive_exit_unchecked', bool_exit_accepted_as_zero=True)

    def test_peer_parse_float_overflow_accepted(self):
        value = p.strict_json('{"unused":1e999}')
        self.assertTrue(math.isinf(value['unused']))
        self.observed('strict_json_exponent_overflow_accepted', nonfinite_float_returned=True)

    def test_peer_hashed_then_unbound_parsed_scan_can_differ(self):
        scan_path = Path(self.refs['group_absence']['path'])
        bad = p.read(scan_path)
        bad['members'] = [{'pgrp': 123}]
        bad['observations'] = [{'pgrp': 123}]
        self.ref('group_absence', bad)
        original_read = p.read
        used = False
        def transient(path):
            nonlocal used
            if Path(path) == scan_path and not used:
                used = True
                anchored_bytes = scan_path.read_bytes()
                good = copy.deepcopy(bad)
                good['members'] = good['observations'] = []
                scan_path.write_text(json.dumps(good))
                value = original_read(path)
                scan_path.write_bytes(anchored_bytes)
                return value
            return original_read(path)
        with patch.object(p, 'read', transient):
            result = p.read(self.run_fixture()['path'])
        self.assertEqual(p.sha(scan_path), self.refs['group_absence']['sha256'])
        self.assertNotEqual(p.read(scan_path)['members'], [])
        self.assertEqual(result['references']['group_absence'], self.refs['group_absence'])
        self.observed('hash_bound_bad_scan_parsed_as_other_transient_bytes', published_record_has_group_members=True)


if __name__ == '__main__':
    names = sorted(n for n in dir(Counterexamples) if n.startswith('test_peer_'))
    result = unittest.TextTestRunner(verbosity=2).run(unittest.TestSuite(Counterexamples(n) for n in names))
    print(json.dumps({'schema': 'native_conagua_preserver_v1_independent_counterexamples',
        'source_sha256': SOURCE_SHA, 'author_fixture_sha256': TEST_SHA,
        'cases': RESULTS, 'all_reproduced': result.wasSuccessful(), 'actual_native_paths_read': False,
        'actual_archive_created': False, 'actual_process_or_lock': False,
        'proof_acceptance': False, 'full_port_complete': False}, sort_keys=True, indent=2))
    raise SystemExit(0 if result.wasSuccessful() else 1)
