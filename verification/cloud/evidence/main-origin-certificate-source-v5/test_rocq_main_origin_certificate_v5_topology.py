#!/usr/bin/env python3
"""Pure metadata and temporary-fake-certificate prefix topology regressions."""
import sys
sys.dont_write_bytecode = True
from contextlib import ExitStack
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import rocq_main_origin_certificate_v5 as candidate
from test_rocq_main_origin_certificate_v5 import CertificateCase
from test_rocq_extend import put, sha


class TopologyTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='synthetic-main-issuer-v5-topology-')
        self.addCleanup(self.tmp.cleanup); self.base = Path(self.tmp.name)
        for name in ('linux_job.run', 'subprocess.Popen', 'subprocess.run', 'fcntl.flock'):
            guard = patch(name, side_effect=AssertionError('real process/proof/lock forbidden'))
            guard.start(); self.addCleanup(guard.stop)

    def tree(self):
        prefix = self.base / 'metadata-prefix'
        (prefix / 'bin').mkdir(parents=True); (prefix / 'lib/nested').mkdir(parents=True)
        (prefix / 'bin/fake-tool').write_text('fake; never executed')
        (prefix / 'lib/nested/regular').write_text('fake library bytes')
        return prefix

    def metadata_only(self, prefix):
        with patch('builtins.open', side_effect=AssertionError('metadata guard must not read bytes')), \
                patch('io.open', side_effect=AssertionError('metadata guard must not read bytes')):
            candidate.supported_prefix_topology(prefix)

    def test_ordinary_tree_is_metadata_only(self):
        self.metadata_only(self.tree())

    def test_prefix_ancestor_scan_root_and_regular_file_aliases_are_supported(self):
        prefix = self.tree(); outside = self.base / 'separate-lib'
        (prefix / 'lib').rename(outside); (prefix / 'lib').symlink_to(outside, target_is_directory=True)
        (prefix / 'bin/file-alias').symlink_to(prefix / 'bin/fake-tool')
        ancestor = self.base / 'ancestor-alias'; ancestor.symlink_to(self.base, target_is_directory=True)
        selected = self.base / 'selected-prefix'; selected.symlink_to(ancestor / 'metadata-prefix', target_is_directory=True)
        self.metadata_only(selected)

    def test_nested_directory_alias_rejected_without_descendant_traversal(self):
        prefix = self.tree(); outside = self.base / 'outside'; outside.mkdir()
        (outside / 'Unlisted.cmi').write_text('unlisted fake library')
        alias = prefix / 'lib/unlisted-directory-alias'; alias.symlink_to(outside, target_is_directory=True)
        original = Path.iterdir
        def checked(path):
            if path in (alias, outside): raise AssertionError('nested directory alias traversed')
            return original(path)
        with patch.object(Path, 'iterdir', checked), self.assertRaisesRegex(RuntimeError, 'nested toolchain directory alias'):
            self.metadata_only(prefix)

    def test_dangling_alias_rejected_before_bytes(self):
        prefix = self.tree(); (prefix / 'lib/dangling').symlink_to(self.base / 'missing')
        with self.assertRaisesRegex(RuntimeError, 'dangling/cyclic'): self.metadata_only(prefix)

    def test_fifo_and_symlink_to_fifo_rejected_before_bytes(self):
        prefix = self.tree(); fifo = prefix / 'lib/fifo'; os.mkfifo(fifo)
        with self.assertRaisesRegex(RuntimeError, 'nonregular toolchain node'): self.metadata_only(prefix)
        fifo.unlink(); outside = self.base / 'outside-fifo'; os.mkfifo(outside)
        (prefix / 'lib/fifo-alias').symlink_to(outside)
        with self.assertRaisesRegex(RuntimeError, 'nonregular toolchain alias target'): self.metadata_only(prefix)

    def test_missing_or_non_directory_scan_roots_rejected(self):
        prefix = self.tree(); (prefix / 'bin/fake-tool').unlink(); (prefix / 'bin').rmdir()
        with self.assertRaisesRegex(RuntimeError, 'scan root'): self.metadata_only(prefix)
        (prefix / 'bin').write_text('not a directory')
        with self.assertRaisesRegex(RuntimeError, 'scan root'): self.metadata_only(prefix)

    def add_alias(self, prefix):
        outside = self.base / 'unlisted-library'; outside.mkdir(); (outside / 'Unlisted.cmi').write_text('not in old inventory')
        (prefix / 'lib/unlisted-directory-alias').symlink_to(outside, target_is_directory=True)

    def test_alias_added_after_certificate_issuance_rejects_before_main_audit(self):
        c = CertificateCase(self.base); issued = c.issue(); self.add_alias(c.main.prefix)
        with patch.object(candidate.main_audit, 'verify_completed_main_extension', side_effect=AssertionError('inventory bytes read too soon')):
            with self.assertRaisesRegex(RuntimeError, 'nested toolchain directory alias'): c.verify(issued['certificate_sha256'])

    def test_alias_added_after_initial_guard_is_rejected_by_later_guard(self):
        c = CertificateCase(self.base); original = candidate.supported_prefix_topology; calls = 0
        def changed(prefix, *args, **kwargs):
            nonlocal calls
            original(prefix, *args, **kwargs); calls += 1
            if calls == 1: self.add_alias(prefix)
        with patch.object(candidate, 'supported_prefix_topology', side_effect=changed), \
                patch.object(candidate, 'CONSUMER_SOURCE', c.consumer):
            with self.assertRaisesRegex(RuntimeError, 'nested toolchain directory alias'):
                candidate.verify_request(c.request_path, c.request_sha)
        self.assertEqual(calls, 1)  # The second call raises inside the real guard.

    def test_alias_inserted_during_final_inventory_is_rejected_by_final_guard(self):
        c = CertificateCase(self.base); issued = c.issue()
        original = candidate.supported_prefix_topology; calls = 0
        def changed(prefix, *args, **kwargs):
            nonlocal calls
            original(prefix, *args, **kwargs); calls += 1
            # Five request guards, then pre-absorb and pre-final-inventory.
            # The eighth guard must catch this new unsupported entry.
            if calls == 7: self.add_alias(prefix)
        with patch.object(candidate, 'supported_prefix_topology', side_effect=changed), \
                patch.object(candidate, 'CONSUMER_SOURCE', c.consumer):
            with self.assertRaisesRegex(RuntimeError, 'nested toolchain directory alias'):
                candidate.verify_certificate(Path(issued['certificate']), issued['certificate_sha256'])
        self.assertEqual(calls, 7)

    def test_immediate_previous_request_schema_is_rejected(self):
        c = CertificateCase(self.base); c.spec['schema'] = 'rocq_main_origin_certificate_request_v4'
        put(c.request_path, c.spec); c.request_sha = sha(c.request_path)
        with self.assertRaises(RuntimeError): c.issue()
        self.assertFalse(c.destination.exists())


if __name__ == '__main__':
    unittest.main()
