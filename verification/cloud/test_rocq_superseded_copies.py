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

    def trace_fixture(self):
        # The first archive represents a historical tar whose file times
        # were rounded to whole seconds. The second uses the retry format.
        tar = {k: c.retry.Entry(v.mode, v.mtime // 10**9 * 10**9, v.data)
               for k, v in self.trees[self.a][0].items()}
        self.stack.enter_context(patch.multiple(
            c, PINS={'older':'pin'}, TRACE_TAR={self.a:'tar-pin'}, TRACE_RETRY={self.b:'retry-pin'}))

        def pin(path, key):
            if path == c.TRACE_INDEX:
                self.assertEqual(key, self.sha)
                return self.raw
            expected = {c.BASE_ARCHIVE:c.retry.V4,
                        c.EVIDENCE/self.a/'build.tar.gz':'tar-pin',
                        c.EVIDENCE/self.b/'build.retry.xz':'retry-pin'}
            self.assertEqual(key, expected[path])
            return path.parent.name

        def archive(name):
            if name == c.BASE_ARCHIVE.parent.name:
                return 'base', {}
            self.assertEqual(name, self.a)
            return name, tar

        def validate(name, tree, objects=None):
            if objects is not None:
                self.assertEqual(objects, self.trees[name][1])
            if name == self.a:
                # history_times independently checks the exact indexed
                # timestamps. The synthetic validator compares all bytes.
                self.assertEqual({k:v.data for k,v in tree.items()}, {k:v.data for k,v in tar.items()})
            else:
                self.assertEqual(tree, self.trees[name][0])

        self.stack.enter_context(patch.object(c, 'committed', side_effect=pin))
        self.stack.enter_context(patch.object(c.retry, 'read_base', side_effect=archive))
        self.stack.enter_context(patch.object(c.retry, 'validate', side_effect=validate))
        self.trace = c.execute('plan', batch='trace')
        self.raw = c.encode(self.trace) + b'\n'
        self.sha = c.digest(self.raw)

    def test_trace_roundtrip_and_single_restore(self):
        self.assertNotIn('times', self.plan)
        self.trace_fixture()
        self.assertEqual(self.trace['copies'], self.plan['copies'])
        self.assertEqual(self.trace['archives'], {self.a:'tar-pin', self.b:'retry-pin'})
        self.assertEqual(set(self.trace['times']), {self.a})
        self.assertEqual(self.trace['times'][self.a]['root_ns'], self.trees[self.a][0][''].mtime)
        expected = {self.a:1, self.b:1}
        self.assertEqual(c.execute('retire', self.sha, batch='trace')['changes'], expected)
        self.assertEqual(c.execute('retire', self.sha, True, batch='trace')['changes'], expected)
        self.assertEqual(c.execute('retire', self.sha, True, batch='trace')['bytes'], 0)
        for n in expected:
            for leaf in ('Protected.vo', 'Fresh.vo', 'DifferentSource.vo'):
                self.assertTrue((self.root/n/leaf).exists())
        c.execute('restore', self.sha, True, self.a, batch='trace')
        self.assertTrue((self.root/self.a/'Copy.vo').exists())
        self.assertFalse((self.root/self.b/'Copy.vo').exists())
        c.execute('restore', self.sha, True, batch='trace')
        for n in expected:
            self.assertEqual(c.retry.scan(self.root/n, objects=True), self.trees[n])
        self.assertEqual(c.execute('plan', batch='trace'), self.trace)

    def test_trace_archive_groups_and_roster(self):
        self.assertEqual(set(c.TRACE_TAR), {'agua-elf-main-return-v5', 'agua-elf-return-trace-v1',
                                          'agua-pending-source-match-v2', 'agua-pending-verdict-v9',
                                          'agua-source-pending-v4'})
        self.assertEqual(set(c.TRACE_RETRY), {'agua-pending-erec-suffix-v9', 'x64-main-read-local-v3'})
        for name in (self.a, c.AUDIT, 'agua-ordered-effects-v8', 'main-stop-acquired-v1',
                     'agua-worker-copy-loop-v7', 'x64-rom-copy-loop-v10', 'agua-pending-verdict-v8'):
            with self.subTest(name=name), self.assertRaises(ValueError):
                c.execute('retire', self.sha, True, name, batch='trace')
        for name in [self.a, next(iter(c.COPY_PINS)), next(iter(c.TRACE_TAR))]:
            with patch.object(c, 'TRACE_RETRY', {name:'overlap'}), self.assertRaises(ValueError):
                c.execute('plan', batch='trace')

    def test_trace_rejects_missing_or_extra_time_records(self):
        self.trace_fixture()
        for times in (None, {}, {self.a:{}, self.b:{}}):
            self.raw = c.encode(dict(self.trace, times=times)) + b'\n'
            self.sha = c.digest(self.raw)
            with self.assertRaisesRegex(ValueError, 'historical time roster'):
                c.execute('retire', self.sha, True, self.b, batch='trace')
            self.assertTrue((self.root/self.b/'Copy.vo').exists())

    def test_trace_changed_tar_time_fails_even_within_same_second(self):
        self.trace_fixture()
        path = self.root/self.a/'receipt.json'
        stamp = path.stat().st_mtime_ns ^ 1
        os.utime(path, ns=(stamp, stamp))
        for action in ('retire', 'restore'):
            with self.assertRaisesRegex(ValueError, 'historical times changed'):
                c.execute(action, self.sha, True, batch='trace')
        self.assertTrue((self.root/self.a/'Copy.vo').exists())

    def test_trace_only_restore_can_repair_root_time(self):
        self.trace_fixture()
        root = self.root/self.a
        stamp = root.stat().st_mtime_ns ^ 1
        os.utime(root, ns=(stamp, stamp))
        with self.assertRaisesRegex(ValueError, 'historical times changed'):
            c.execute('retire', self.sha, True, batch='trace')
        c.execute('restore', self.sha, True, self.a, batch='trace')
        self.assertEqual(c.retry.scan(root, objects=True), self.trees[self.a])

    def test_trace_restore_rechecks_actual_root_time(self):
        self.trace_fixture()
        root = self.root/self.a
        stamp = root.stat().st_mtime_ns ^ 1
        os.utime(root, ns=(stamp, stamp))
        with patch.object(c, 'change'), self.assertRaisesRegex(ValueError, 'historical times changed'):
            c.execute('restore', self.sha, True, self.a, batch='trace')

    def test_trace_retry_keeps_exact_time_check_before_first_removal(self):
        self.trace_fixture()
        path = self.root/self.b/'receipt.json'
        stamp = path.stat().st_mtime_ns ^ 1
        os.utime(path, ns=(stamp, stamp))
        with self.assertRaisesRegex(ValueError, 'non-object tree changed'):
            c.execute('retire', self.sha, True, batch='trace')
        self.assertTrue((self.root/self.a/'Copy.vo').exists())
