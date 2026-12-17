"""Synthetic storage trees only. No live proof paths or proof commands."""
from contextlib import ExitStack
import fcntl
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import rocq_superseded_copies as c


class Superseded(unittest.TestCase):
    def setUp(self):
        self.stack = ExitStack()
        self.addCleanup(self.stack.close)
        self.root = Path(self.stack.enter_context(tempfile.TemporaryDirectory())).resolve()
        self.a, self.b = names = ['trial-v1', 'trial-v2']
        self.stack.enter_context(patch.multiple(c, BASE=self.root, DEFAULT_LOCK=self.root / 'proof.lock',
                                                 PINS={n:'pin' for n in names}))
        c.DEFAULT_LOCK.touch()
        (self.root / 'recovery').mkdir()
        self.audit = self.root / c.AUDIT
        self.audit.mkdir()
        self.audit_inputs = {}
        for m in ('Copy', 'Protected', 'Fresh', 'DifferentSource'):
            payload = b'object-' + m.encode()
            (self.audit / (m + '.vo')).write_bytes(payload)
            self.audit_inputs[m + '.vo'] = (c.digest(payload), c.digest(m.encode()))
        self.trees = {}
        for name in names:
            d = self.root / name
            d.mkdir()
            (d / 'compiled').mkdir()
            rc = d / 'receipt.json'
            rc.write_bytes(c.encode(dict(inputs={str(d/'Protected.vo'):'hash'}, expected_outputs=[str(d/'Fresh.vo')])))
            (d / 'result.json').write_bytes(c.encode(dict(
                status='compiled_diagnostic_not_kernel_checked', compile_only=True, recursive_kernel_checked=False,
                failed_modules={}, blocked_modules={}, commands=[dict(receipt=str(rc))],
                reused_modules=['Copy', 'Protected', 'DifferentSource'], compiled_modules=['Fresh'])))
            for obj, (key, src) in self.audit_inputs.items():
                m = obj[:-3]
                (d / obj).write_bytes((self.audit / obj).read_bytes())
                (d / 'compiled' / (m+'.json')).write_bytes(c.encode(dict(
                    module=m, object_sha256=key, source_sha256='other' if m=='DifferentSource' else src,
                    kind='compiled' if m=='Fresh' else 'reused_successful_linux_compile')))
            self.trees[name] = c.retry.scan(d, objects=True)
        self.stack.enter_context(patch.object(c, 'recovery_source', return_value=self.audit_inputs))
        self.stack.enter_context(patch.object(c.retry, 'read_base', return_value=('base', {})))
        self.stack.enter_context(patch.object(c.retry, 'decode',
            side_effect=lambda base, key, name: (name, self.trees[name][0])))
        self.stack.enter_context(patch.object(c.retry, 'validate',
            side_effect=lambda name, tree, objects=None: self.assertEqual(
                self.trees[name], (tree, objects if objects is not None else self.trees[name][1]))))
        self.stack.enter_context(patch.object(c, 'committed', side_effect=self.committed))
        self.plan = c.execute('plan')
        self.raw = c.encode(self.plan) + b'\n'
        self.sha = c.digest(self.raw)

    def committed(self, path, pin):
        if path == c.INDEX:
            self.assertEqual(pin, self.sha)
            return self.raw
        return path.parent.name

    def run_case(self, action='retire', only=None):
        return c.execute(action, self.sha, True, only)

    def test_selection_and_round_trip(self):
        for n in [self.a, self.b]:
            self.assertEqual(set(self.plan['copies'][n]), {'Copy.vo'})
        expected = {self.a:1, self.b:1}
        self.assertEqual(c.execute('retire', self.sha)['changes'], expected)
        self.assertTrue((self.root/self.a/'Copy.vo').exists())
        self.assertEqual(self.run_case()['changes'], expected)
        self.assertEqual(self.run_case()['bytes'], 0)
        self.assertTrue((self.root/self.a/'Fresh.vo').exists())
        self.assertTrue((self.root/self.a/'Protected.vo').exists())
        self.assertTrue((self.root/self.a/'DifferentSource.vo').exists())
        self.assertEqual(self.run_case('restore', self.a)['changes'], {self.a:1})
        self.assertFalse((self.root/self.b/'Copy.vo').exists())
        self.assertEqual(self.run_case('restore')['changes'], {self.a:0, self.b:1})
        self.assertEqual(c.execute('plan'), self.plan)
        for n in [self.a, self.b]:
            self.assertEqual(c.retry.scan(self.root/n, objects=True), self.trees[n])
            self.assertFalse(os.path.samefile(self.audit/'Copy.vo', self.root/n/'Copy.vo'))

    def test_late_changed_archive_stops_before_first_removal(self):
        (self.root/self.b/'receipt.json').write_bytes(b'changed')
        with self.assertRaises(ValueError):
            self.run_case()
        self.assertTrue((self.root/self.a/'Copy.vo').exists())

    def test_wrong_metadata(self):
        (self.root/self.b/'Copy.vo').chmod(0o400)
        with self.assertRaises(ValueError):
            self.run_case()
        self.assertTrue((self.root/self.a/'Copy.vo').exists())

    def test_changed_recovery_bytes(self):
        (self.audit/'Copy.vo').write_bytes(b'other')
        with self.assertRaisesRegex(ValueError, 'audit object differs'):
            self.run_case()
        self.assertTrue((self.root/self.a/'Copy.vo').exists())

    def test_alias_links(self):
        os.link(self.audit/'Copy.vo', self.root/'linked')
        with self.assertRaises(ValueError):
            self.run_case()
        (self.root/'linked').unlink()
        (self.root/self.a/'Copy.vo').unlink()
        (self.root/self.a/'Copy.vo').symlink_to(self.audit/'Copy.vo')
        with self.assertRaises(ValueError):
            self.run_case('restore')

    def test_interrupted_restoration(self):
        (self.root/self.b/'Copy.vo').unlink()
        self.assertEqual(self.run_case('restore')['changes'][self.b], 1)
        self.assertEqual(c.execute('plan'), self.plan)

    def test_refuse_existing_file(self):
        self.run_case()
        original = c.restore_one
        def race(staging, fd, leaf, attrs, payload):
            (self.root/self.a/leaf).write_bytes(b'stranger')
            original(staging, fd, leaf, attrs, payload)
        with patch.object(c,'restore_one',race), self.assertRaises(FileExistsError):
            self.run_case('restore',self.a)
        self.assertEqual((self.root/self.a/'Copy.vo').read_bytes(), b'stranger')

    def test_disallow_unsupported_roots_and_phases(self):
        for name in (c.AUDIT, 'agua-worker-reader-joined-v1', '../other'):
            with self.assertRaises(ValueError):
                self.run_case('retire', name)
        tree = self.trees[self.a][0].copy()
        for change in [dict(compile_only=False), dict(recursive_kernel_checked=True), dict(status='failed')]:
            data = c.parse(tree['result.json'].data)
            tree['result.json'] = c.retry.Entry(0o600, 0, c.encode(dict(data, **change)))
            with self.assertRaises(ValueError):
                c.select(self.a, tree, self.audit_inputs)

    def test_batch_isolation(self):
        with self.assertRaises(ValueError):
            c.execute('retire', self.sha, True, self.a, batch='copy')
        with self.assertRaises(ValueError):
            c.execute('plan', batch='other')
        with patch.object(c, 'COPY_PINS', {self.a:'overlap'}), self.assertRaises(ValueError):
            c.execute('plan', batch='copy')
        with patch.multiple(c, COPY_PINS=c.PINS, PINS={'older':'pin'}):
            self.assertEqual(c.execute('plan', batch='copy'), self.plan)
            with patch.object(c, 'committed', return_value=self.raw) as read, self.assertRaises(ValueError):
                c.execute('retire', self.sha, True)
            read.assert_called_with(c.INDEX, self.sha)
            with patch.object(c, 'INDEX', c.COPY_INDEX):
                self.assertEqual(c.execute('retire', self.sha, True, batch='copy')['changes'][self.a], 1)
                self.assertEqual(c.execute('restore', self.sha, True, batch='copy')['changes'][self.b], 1)

    def test_active_proof_lock(self):
        with c.DEFAULT_LOCK.open('rb') as f:
            fcntl.flock(f, fcntl.LOCK_EX)
            with self.assertRaises(BlockingIOError):
                self.run_case()
