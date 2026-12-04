#!/usr/bin/env python3
"""The six preserved V4 terminal attacks must now refuse; no real evidence."""
import sys
sys.dont_write_bytecode = True
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import rocq_main_origin_certificate_v5 as candidate
from test_rocq_main_origin_certificate_v5 import CertificateCase


class TerminalTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='synthetic-main-issuer-v5-terminal-')
        self.addCleanup(self.tmp.cleanup); self.base = Path(self.tmp.name)
        for name in ('linux_job.run', 'subprocess.Popen', 'subprocess.run', 'fcntl.flock'):
            guard = patch(name, side_effect=AssertionError('real process/proof/lock forbidden'))
            guard.start(); self.addCleanup(guard.stop)

    def attack(self, point, kind):
        c = CertificateCase(self.base); inserted = False; added = None
        def insert():
            nonlocal inserted, added
            self.assertFalse(inserted); inserted = True
            if kind == 'alias':
                outside = self.base / 'late-unlisted-directory'; outside.mkdir()
                (outside / 'Unlisted.cmi').write_text('UNLISTED SYNTHETIC LIBRARY\n')
                (c.main.prefix / 'lib/late-directory-alias').symlink_to(outside, target_is_directory=True)
            else:
                added = 'bin/unlisted-late-tool' if point == 'gather' else 'lib/unlisted-late.cmi'
                (c.main.prefix / added).write_text('LATE UNLISTED SYNTHETIC FILE\n')
        expected = 'nested toolchain directory alias' if kind == 'alias' else 'terminal toolchain file membership'
        original_code = candidate.code_guard; calls = 0; armed = False
        if point == 'validate': issued = c.issue()
        def code():
            nonlocal calls, armed
            original_code(); calls += 1
            if point == 'gather' and calls == 2: insert()
            if point == 'issue' and calls == 9: insert()
            if point == 'validate' and calls == 4: armed = True
        original_binding = candidate.main_audit.Audit.check_bindings
        def bindings(audit):
            nonlocal armed
            result = original_binding(audit)
            if armed:
                armed = False; insert()
            return result
        with patch.object(candidate, 'code_guard', side_effect=code), \
                patch.object(candidate.main_audit.Audit, 'check_bindings', new=bindings), \
                patch.object(candidate, 'CONSUMER_SOURCE', c.consumer):
            with self.assertRaisesRegex(RuntimeError, expected):
                if point == 'gather': candidate.verify_request(c.request_path, c.request_sha)
                elif point == 'validate': candidate.verify_certificate(Path(issued['certificate']), issued['certificate_sha256'])
                else: candidate.issue(c.request_path, c.request_sha, c.destination)
        self.assertTrue(inserted)
        self.assertEqual(calls, {'gather': 2, 'validate': 4, 'issue': 9}[point])
        if kind == 'file':
            # Ordinary files are supported types, but membership is explicitly
            # anchored. Refusal must not come from treating all files as unsafe.
            self.assertIn(added, candidate.supported_prefix_topology(c.main.prefix))
            inventory = candidate.main_audit.full.read(c.main.identity_path)['library_sha256']
            self.assertNotIn(added, inventory)
        if point == 'issue': self.assertTrue((c.destination / 'main-origin-certificate.json').exists())

    def test_exact_membership_is_metadata_only_and_detects_added_or_missing_file(self):
        prefix = self.base / 'prefix'; (prefix / 'bin').mkdir(parents=True); (prefix / 'lib').mkdir()
        file = prefix / 'bin/fake'; file.write_text('fake bytes')
        expected = {'bin/fake': '0' * 64}
        def checked():
            with patch('builtins.open', side_effect=AssertionError('metadata scan read bytes')), \
                    patch('io.open', side_effect=AssertionError('metadata scan read bytes')):
                return candidate.supported_prefix_topology(prefix, expected)
        self.assertEqual(checked(), {'bin/fake'})
        added = prefix / 'lib/added.cmi'; added.write_text('extra')
        with self.assertRaisesRegex(RuntimeError, 'file membership'): checked()
        added.unlink(); file.unlink()
        with self.assertRaisesRegex(RuntimeError, 'file membership'): checked()


def add_test(point, kind):
    def test(self): self.attack(point, kind)
    test.__name__ = 'test_final_' + point + '_' + kind + '_insertion_rejected'
    setattr(TerminalTests, test.__name__, test)

for _point in ('gather', 'validate', 'issue'):
    for _kind in ('alias', 'file'):
        add_test(_point, _kind)

if __name__ == '__main__':
    unittest.main()
