import os
from pathlib import Path
import tempfile
from unittest import TestCase
from unittest.mock import patch

import release_proof_read_cache as idle


class Advice(TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.parent = Path(tmp.name).resolve()
        self.root = self.parent / 'tree'
        self.root.mkdir()
        self.src = self.root / 'test'
        self.src.write_bytes(b'invariant')

    def test_regular_only(self):
        (self.root / 'empty').touch()
        (self.root / 'child').mkdir()
        (self.root / 'child' / 'alias').symlink_to(self.src)
        (self.root / 'cycle').symlink_to(self.root)
        os.mkfifo(self.root / 'fifo')
        before = self.src.stat()
        with patch.object(os, 'posix_fadvise') as call:
            result = idle.advise(self.root, os.getuid())
        self.assertEqual((result['files'],result['bytes']), (1,9))
        call.assert_called_once()
        self.assertEqual(call.call_args.args[1:], (0,0,os.POSIX_FADV_DONTNEED))
        self.assertEqual(self.src.stat(), before)
        self.assertEqual(self.src.read_bytes(), b'invariant')

    def test_owner(self):
        with patch.object(os, 'posix_fadvise') as call:
            self.assertEqual(idle.advise(self.root, os.getuid()+1)['files'],0)
        call.assert_not_called()

    def test_root(self):
        alias = self.parent / 'alias'
        alias.symlink_to(self.root)
        with self.assertRaises(ValueError):
            idle.advise(alias, os.getuid())

    def test_changed(self):
        with patch.object(os,'posix_fadvise',side_effect=lambda *args:self.src.write_bytes(b'changed')):
            with self.assertRaisesRegex(ValueError,'during'):
                idle.advise(self.root, os.getuid())

    def test_failure(self):
        with patch.object(os,'posix_fadvise',side_effect=OSError):
            with self.assertRaises(OSError):
                idle.advise(self.root, os.getuid())
