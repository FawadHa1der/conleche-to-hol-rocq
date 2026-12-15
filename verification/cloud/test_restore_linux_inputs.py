"""Restore synthetic archives without running or trusting any archived code."""
import hashlib
import io
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import restore_linux_inputs as restore


class RestoreTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name)
        self.out = self.base / 'proof'

    def archive(self, names, kind=tarfile.REGTYPE):
        data = io.BytesIO()
        with tarfile.open(fileobj=data, mode='w:gz') as archive:
            for name in names:
                entry = tarfile.TarInfo(name)
                entry.type = kind
                entry.size = 2 if entry.isreg() else 0
                archive.addfile(entry, io.BytesIO(b'ok'))
        blob = data.getvalue()
        parts = [self.base / 'a', self.base / 'b']
        parts[0].write_bytes(blob[:19])
        parts[1].write_bytes(blob[19:])
        return parts, hashlib.sha256(blob).hexdigest(), {'old/run': 'current'}

    def test_split_selected_and_repeat(self):
        args = self.archive(['old/run/x/log', 'old/runner/log', 'other/file'])
        for _ in range(2):
            result = restore.restore(self.out, *args)
            self.assertEqual(result['files'], 1)
        self.assertEqual((self.out / 'current/x/log').read_bytes(), b'ok')
        self.assertEqual([p.name for p in self.out.rglob('*') if p.is_file()], ['log'])

    def test_changed_archive_creates_nothing(self):
        parts, digest, roots = self.archive(['old/run/a'])
        parts[1].write_bytes(b'changed')
        with self.assertRaisesRegex(ValueError, 'digest mismatch'):
            restore.restore(self.out, parts, digest, roots)
        self.assertFalse(self.out.exists())

    def test_bad_paths_and_missing_prefix(self):
        for name in ('/old/run/x', 'old/run/../x', 'old/runner/x', 'old/run'):
            with self.subTest(name=name), self.assertRaises(ValueError):
                restore.restore(self.out, *self.archive([name]))

    def test_refuse_links_and_duplicates(self):
        for kind in (tarfile.SYMTYPE, tarfile.LNKTYPE, tarfile.FIFOTYPE):
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                restore.restore(self.out, *self.archive(['old/run/x'], kind))
        with self.assertRaises(ValueError):
            restore.restore(self.out, *self.archive(['old/run/x', 'old/run/./x']))

    def test_keep_conflict(self):
        args = self.archive(['old/run/a'])
        dst = self.out / 'current/a'
        dst.parent.mkdir(parents=True)
        dst.write_bytes(b'mine')
        with self.assertRaisesRegex(ValueError, 'preserving conflicting file'):
            restore.restore(self.out, *args)
        self.assertEqual(dst.read_bytes(), b'mine')

    def test_never_follow_destination_link(self):
        self.out.mkdir()
        (self.out / 'current').symlink_to(self.base, target_is_directory=True)
        with self.assertRaisesRegex(ValueError, 'symlink'):
            restore.restore(self.out, *self.archive(['old/run/escape']))
        self.assertFalse((self.base / 'escape').exists())

    def test_missing_hol_source_then_offline(self):
        payload = b'test archive'
        with patch.object(restore, 'ARCHIVE_SHA256', hashlib.sha256(payload).hexdigest()), \
                patch.object(restore.subprocess, 'check_output', return_value=payload) as fetch:
            first = restore.hol_source(self.out)
            self.assertEqual(restore.hol_source(self.out), first)
            fetch.assert_called_once()
            path = Path(first['path'])
            self.assertEqual(path.read_bytes(), payload)
            path.write_bytes(b'mine')
            with self.assertRaisesRegex(ValueError, 'preserving conflicting'):
                restore.hol_source(self.out)
            self.assertEqual(path.read_bytes(), b'mine')

    def test_corrupt_hol_download_not_published(self):
        with patch.object(restore.subprocess, 'check_output', return_value=b'bad'):
            with self.assertRaisesRegex(ValueError, 'unexpected HOL source'):
                restore.hol_source(self.out)
        self.assertFalse(self.out.exists())


if __name__ == '__main__':
    unittest.main()
