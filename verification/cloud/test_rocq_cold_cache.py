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
        self.stack = stack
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
            index = dict(copies=index, manifest_sha256=name[len('reviewed-'):-len('-copies-v1')])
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

    def worker_fixture(self):
        # In these synthetic stores, x exists in all three while z has
        # no copy in the first store. V1 is already sparse.
        self.update()
        self.initial = self.snapshot()
        pins = {}
        with patch.object(self, 'pins', pins):
            self.u = self.make('reviewed-a-copies-v1', [b'x', b'y'])
            self.v = self.make('reviewed-b-copies-v1', [b'z', b'x'])
            self.w = self.make('reviewed-c-copies-v1', [b'x', b'z', b't'])
        self.stack.enter_context(patch.object(c, 'WORKER_PINS', pins))
        self.worker_before = self.snapshot()
        self.worker_plan = c.execute('plan', batch='worker')
        raw = c.encode(self.worker_plan) + b'\n'
        self.worker_sha = c.digest(raw)
        path = self.repo / c.WORKER_PLAN
        path.parent.mkdir(parents=True)
        path.write_bytes(raw)
        for args in [('add', '.'), ('commit', '-qm', 'worker')]:
            subprocess.run(['git', '-c', 'user.name=Fixture', '-c', 'user.email=fixture@example.invalid',
                            *args], cwd=self.repo, check=True, env={'HOME': str(self.tmp), 'PATH': '/usr/bin:/bin',
                                                               'GIT_CONFIG_NOSYSTEM': '1'})

    def worker_update(self, action='retire', only=None):
        return c.execute(action, self.worker_sha, True, only, batch='worker')

    def test_worker_batch_is_independent_and_reversible(self):
        self.worker_fixture()
        self.assertEqual(self.worker_plan['stores'], sorted(c.WORKER_PINS))
        self.assertEqual(self.worker_plan['indexes'], c.WORKER_PINS)
        self.assertEqual(c.execute('retire', self.worker_sha, batch='worker')['changes'], 3)
        self.assertEqual(self.worker_before, self.snapshot())
        report = self.worker_update()
        self.assertEqual(report['changes'], 3)
        self.assertIs(report['proof_acceptance'], False)
        self.assertIs(report['full_port_complete'], False)
        self.assertEqual(self.worker_update()['changes'], 0)
        self.assertTrue((self.u / self.key).exists())
        self.assertTrue((self.v / c.digest(b'z' * 22000)).exists())
        self.assertFalse((self.v / self.key).exists())
        self.assertEqual(self.worker_update('restore', self.w.name)['changes'], 2)
        self.assertFalse((self.v / self.key).exists())
        self.assertEqual(self.worker_update('restore')['changes'], 1)
        self.assertEqual(self.snapshot(), self.worker_before)
        self.assertFalse(os.path.samefile(self.u / self.key, self.v / self.key))
        self.assertEqual(self.update('restore')['changes'], 3)
        self.assertEqual(c.execute('plan'), self.plan)
        self.assertEqual(c.execute('plan', batch='worker'), self.worker_plan)

    def test_worker_selector_and_pin_isolation(self):
        self.assertEqual(len(c.WORKER_PINS), 3)
        self.assertEqual({name[:15] for name in c.WORKER_PINS},
                         {'reviewed-59fa17', 'reviewed-94b38f', 'reviewed-b4393b'})
        self.worker_fixture()
        with self.assertRaises(ValueError):
            self.worker_update(only=self.a.name)
        with self.assertRaises(ValueError):
            self.update(only=self.v.name)
        with self.assertRaises(ValueError):
            c.execute('plan', batch='unknown')
        with patch.object(c, 'WORKER_PINS', c.PINS), self.assertRaisesRegex(ValueError, 'overlapping'):
            c.execute('plan', batch='worker')
        with patch.object(c, 'WORKER_PLAN', c.PLAN), self.assertRaisesRegex(ValueError, 'overlapping'):
            self.worker_update()
        with self.assertRaisesRegex(ValueError, 'wrong plan digest'):
            c.execute('retire', self.pin, True, batch='worker')
        with self.assertRaisesRegex(ValueError, 'wrong plan digest'):
            c.execute('retire', self.worker_sha, True)
        self.assertEqual(self.snapshot(), self.worker_before)

    def test_worker_missing_blob_requires_prior_plan(self):
        self.worker_fixture()
        (self.v / self.key).unlink()
        with self.assertRaisesRegex(ValueError, 'missing original blob'):
            c.execute('plan', batch='worker')
        self.assertEqual(self.worker_update()['changes'], 2)
        self.assertEqual(self.worker_update('restore')['changes'], 3)
        self.assertEqual(self.worker_before, self.snapshot())

    def test_worker_postcheck_detects_changed_primary(self):
        self.worker_fixture()
        original = c.change
        def change_then_damage(*args):
            original(*args)
            (self.u / self.key).write_bytes(zlib.compress(b'y' * 22000))
        with patch.object(c, 'change', change_then_damage), self.assertRaisesRegex(ValueError, 'compressed object'):
            self.worker_update()
        with self.assertRaisesRegex(ValueError, 'compressed object'):
            self.worker_update('restore')
        self.assertFalse((self.v / self.key).exists())

    def test_worker_checks_proof_and_native_locks(self):
        self.worker_fixture()
        with c.DEFAULT_LOCK.open('rb') as stream:
            fcntl.flock(stream, fcntl.LOCK_EX)
            with self.assertRaises(BlockingIOError):
                self.worker_update()
        with c.directory(self.native) as fd:
            fcntl.flock(fd, fcntl.LOCK_EX)
            with self.assertRaises(BlockingIOError):
                self.worker_update()
        self.assertEqual(self.worker_before, self.snapshot())

    def test_exclusive_lock(self):
        with c.DEFAULT_LOCK.open('rb') as stream:
            fcntl.flock(stream, fcntl.LOCK_EX)
            with self.assertRaises(BlockingIOError):
                self.update()
        self.assertEqual(self.snapshot(), self.before)


if __name__ == '__main__':
    unittest.main()
