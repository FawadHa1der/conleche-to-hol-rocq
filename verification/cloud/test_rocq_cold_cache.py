"""Tiny private Linux recovery stores and disposable Git repositories only."""
from contextlib import ExitStack
import fcntl
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
import zlib

import rocq_cold_cache as c


class ColdCache(unittest.TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        self.tmp = Path(stack.enter_context(TemporaryDirectory())).resolve()
        self.repo = self.tmp / 'repo'
        self.repo.mkdir()
        self.native = self.tmp / 'native'
        self.native.mkdir()
        self.cache = self.native / 'recovery'
        self.cache.mkdir()
        self.pins = {}
        stack.enter_context(patch.multiple(c, NATIVE=self.native, REPO=self.repo,
                                          DEFAULT_LOCK=self.tmp / 'lock', PINS=self.pins))
        c.DEFAULT_LOCK.touch()
        self.key = c.digest(b'x' * 22000)
        self.a = self.make('branches-copies-v1', [b'x', b'y'])
        self.b = self.make('history-copies-v1', [b'x', b'z'])
        self.d = self.make('reviewed-digest-copies-v1', [b'x', b'z', b't'])
        self.before = self.snapshot()
        self.path = self.repo / c.PLAN
        self.path.parent.mkdir(parents=True)
        self.plan = c.execute('plan')
        raw = c.encode(self.plan) + b'\n'
        self.path.write_bytes(raw)
        self.pin = c.digest(raw)
        for args in [('init', '-q'), ('add', '.'), ('commit', '-qm', 'fixture')]:
            subprocess.run(['git', '-c', 'user.name=Fixture', '-c', 'user.email=fixture@example.invalid',
                            *args], cwd=self.repo, check=True, env={'HOME': str(self.tmp), 'PATH': '/usr/bin:/bin',
                                                               'GIT_CONFIG_NOSYSTEM': '1'})

    def make(self, name, contents):
        folder = self.cache / name
        folder.mkdir()
        rows = {}
        for i, seed in enumerate(contents):
            payload = seed * 22000
            key = c.digest(payload)
            path = folder / key
            path.write_bytes(zlib.compress(payload, 3))
            path.chmod(0o600 if i else 0o640)
            ts = 1700000000123456789 + i
            os.utime(path, ns=(ts, ts))
            rows[seed.decode() + '.vo'] = [key, 0o600, ts, len(payload)]
        index = {'old': rows}
        if name.startswith('reviewed-'):
            index = dict(copies=index, manifest_sha256='digest')
        if name.startswith('history-'):
            index['times'] = {'old': {}}
        raw = c.encode(index)
        (folder / 'index.json').write_bytes(raw)
        self.pins[name] = c.digest(raw)
        return folder

    def snapshot(self):
        return {p: (p.read_bytes(), c.metadata(p.stat())) for p in self.cache.glob('*/*')}

    def update(self, action='retire', only=None):
        return c.execute(action, self.pin, True, only)

    def test_round_trip(self):
        self.assertEqual(c.execute('retire', self.pin)['changes'], 3)
        self.assertEqual(self.snapshot(), self.before)
        report = self.update()
        self.assertEqual((report['retained'], report['changes']), (4, 3))
        self.assertEqual(self.update()['changes'], 0)
        self.assertFalse((self.b / self.key).exists())
        self.assertEqual(self.update('restore', self.b.name)['changes'], 1)
        self.assertTrue((self.b / self.key).exists())
        self.assertFalse((self.d / self.key).exists())
        self.assertEqual(self.update('restore')['changes'], 2)
        self.assertEqual(self.update('restore')['changes'], 0)
        self.assertEqual(self.snapshot(), self.before)
        self.assertTrue(all(p.stat().st_nlink == 1 for p in self.before))

    def test_missing_or_mutated_index(self):
        (self.d / 'index.json').write_bytes(b'{}')
        with self.assertRaisesRegex(ValueError, 'index'):
            self.update()
        self.assertTrue((self.b / self.key).exists())

    def test_plan_must_be_committed_and_pinned(self):
        self.path.write_bytes(b'{}')
        with self.assertRaisesRegex(ValueError, 'digest'):
            self.update()
        self.pin = c.digest(self.path.read_bytes())
        with self.assertRaisesRegex(ValueError, 'Git blob'):
            self.update()
        self.assertEqual(self.snapshot(), self.before)

    def test_corrupt_or_different_compression(self):
        old = self.d / self.key
        for data in [b'broken', old.read_bytes() + b'extra', zlib.compress(b'x' * 22000, 9)]:
            old.write_bytes(data)
            with self.assertRaisesRegex(ValueError, 'unequal compressed bytes'):
                self.update()
            self.assertTrue((self.b / self.key).exists())

    def test_altered_primary(self):
        self.update()
        for data in [zlib.compress(b'y' * 22000), zlib.compress(b'x' * 22000) + b'extra',
                     zlib.compress(b'x' * 22001)]:
            (self.a / self.key).write_bytes(data)
            with self.assertRaisesRegex(ValueError, 'compressed object'):
                self.update('restore')
            self.assertFalse((self.b / self.key).exists())

    def test_interrupted_retirement_and_restore(self):
        (self.b / self.key).unlink()
        self.assertEqual(self.update()['changes'], 2)
        self.assertEqual(self.update('restore', self.d.name)['changes'], 2)
        self.assertEqual(self.update('restore')['changes'], 1)
        self.assertEqual(self.snapshot(), self.before)

    def test_targets_reject_aliases(self):
        alias = self.tmp / 'hard'
        path = self.d / self.key
        os.link(path, alias)
        with self.assertRaises(ValueError):
            self.update()
        path.unlink()
        path.symlink_to(alias)
        with self.assertRaises(ValueError):
            self.update()
        self.assertTrue((self.b / self.key).exists())

    def test_store_rejects_symlink(self):
        dest = self.tmp / 'linked'
        self.a.rename(dest)
        self.a.symlink_to(dest, target_is_directory=True)
        with self.assertRaises(OSError):
            self.update()

    def test_wrong_metadata(self):
        (self.b / self.key).chmod(0o444)
        with self.assertRaisesRegex(ValueError, 'plan differs'):
            self.update()
        self.assertTrue((self.d / self.key).exists())

    def test_extra_blob(self):
        (self.a / ('7' * 64)).write_bytes(b'unrelated')
        with self.assertRaisesRegex(ValueError, 'unexpected entry'):
            self.update()

    def test_racing_writer(self):
        self.update()
        original = c.restore
        def race(staging, fd, leaf, payload, attrs):
            (self.b / leaf).write_bytes(b'other')
            original(staging, fd, leaf, payload, attrs)
        with patch.object(c, 'restore', race), self.assertRaises(FileExistsError):
            self.update('restore', self.b.name)
        self.assertEqual((self.b / self.key).read_bytes(), b'other')
        self.assertEqual(list(self.cache.glob('.restore-*')), [])

    def test_exclusive_lock(self):
        with c.DEFAULT_LOCK.open('rb') as stream:
            fcntl.flock(stream, fcntl.LOCK_EX)
            with self.assertRaises(BlockingIOError):
                self.update()
        self.assertEqual(self.snapshot(), self.before)


if __name__ == '__main__':
    unittest.main()
