"""Synthetic cache tests. No live proof inputs or evidence."""
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import rocq_startup_copies as cache
from rocq_startup_copies import retry


class Copies(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.folder = Path(tmp.name)
        self.copy = self.folder / 'Dup.vo'
        self.payload = b'compiler object'
        self.copy.write_bytes(self.payload)
        self.copy.chmod(0o640)
        self.store = self.folder / 'store'
        self.store.mkdir()
        self.src = self.enterContext(retry.directory(self.folder))
        self.dst = self.enterContext(retry.directory(self.store))
        self.key = retry.digest(self.payload)
        self.candidates = {'Dup.vo': self.key}
        self.rows = cache.collect(self.src, self.dst, self.candidates, set())
        self.stamp = self.folder.stat().st_mtime_ns

    def update(self, action):
        cache.check_rows(self.rows, self.candidates)
        cache.verify(self.src, self.dst, self.rows, action, {})
        cache.update(self.src, self.dst, self.rows, action, self.stamp)

    def test_restore_mode_time_and_bytes(self):
        mode = cache.metadata(self.copy.stat())
        self.update('compact')
        self.assertFalse(self.copy.exists())
        self.update('check')
        self.assertEqual(self.stamp, self.folder.stat().st_mtime_ns)
        self.update('restore')
        self.assertEqual(mode, cache.metadata(self.copy.stat()))
        self.assertEqual(self.copy.read_bytes(), self.payload)
        self.assertEqual(self.stamp, self.folder.stat().st_mtime_ns)
        self.update('restore')

    def test_bad_cache_blocks_compaction(self):
        with (self.store / self.key).open('ab') as data:
            data.write(b'trailer')
        with self.assertRaisesRegex(ValueError, 'wrong compressed'):
            self.update('compact')
        self.assertEqual(self.copy.read_bytes(), self.payload)

    def test_changed_copy_preserved(self):
        self.copy.write_bytes(b'altered')
        for action in ['compact', 'check', 'restore']:
            with self.assertRaisesRegex(ValueError, 'changed copy'):
                self.update(action)
        self.assertEqual(self.copy.read_bytes(), b'altered')

    def test_no_link_or_overwrite(self):
        self.update('compact')
        self.copy.symlink_to(self.store / self.key)
        with self.assertRaisesRegex(ValueError, 'unsafe copy'):
            self.update('restore')
        self.assertTrue(self.copy.is_symlink())

    def test_reject_extra_entry(self):
        self.rows['../escape.vo'] = self.rows['Dup.vo']
        with self.assertRaisesRegex(ValueError, 'roster'):
            self.update('compact')

    def test_metadata_restrictions(self):
        self.rows['Dup.vo'][1] = 0o4700
        with self.assertRaisesRegex(ValueError, 'invalid cache entry'):
            self.update('compact')

    def test_recover_mtime_after_interruption(self):
        old = retry.Entry(0o700, 40, None)
        tree = {'': old, 'compiled': old}
        changed = {'': retry.Entry(0o700, 41, None), 'compiled': old}
        with self.assertRaisesRegex(ValueError, 'non-object'):
            cache.matches(tree, changed.copy(), 'compact')
        cache.matches(tree, changed.copy(), 'restore')
        changed['compiled'] = changed['']
        with self.assertRaisesRegex(ValueError, 'non-object'):
            cache.matches(tree, changed, 'restore')

    def test_staging_io_error_leaves_no_partial_output(self):
        self.update('compact')
        with patch.object(retry, 'set_meta', side_effect=OSError('full')):
            with self.assertRaisesRegex(OSError, 'full'):
                self.update('restore')
        self.assertFalse(self.copy.exists())
        self.assertEqual(len(list(self.store.iterdir())), 1)
        self.update('restore')
        self.assertEqual(self.copy.read_bytes(), self.payload)

    def test_atomic_publish_refuses_existing_target(self):
        self.copy.write_bytes(b'changed')
        with self.assertRaises(FileExistsError):
            cache.publish(self.src, self.dst, self.copy.name, *self.rows[self.copy.name])
        self.assertEqual(self.copy.read_bytes(), b'changed')

    def test_resume_compacted_prefix(self):
        self.update('compact')
        self.update('compact')
        self.update('restore')
        self.assertEqual(self.copy.read_bytes(), self.payload)

    def test_compact_requires_full_preflight(self):
        with patch('sys.argv', ['cache', 'compact', '--index-sha256', self.key]), \
             patch.object(cache, 'run', side_effect=ValueError('late corruption')) as run:
            with self.assertRaisesRegex(ValueError, 'late corruption'):
                cache.main()
            self.assertEqual([call.args[0].action for call in run.call_args_list], ['check'])

    def test_no_hardlinks(self):
        os.link(self.copy, self.folder / 'extra.vo')
        with self.assertRaisesRegex(ValueError, 'unsafe copy'):
            self.update('compact')

    def test_deduplicated(self):
        again = cache.collect(self.src, self.dst, self.candidates, {self.key})
        self.assertEqual(self.rows, again)
        self.assertEqual(len(list(self.store.iterdir())), 1)

    def test_protect_even_failed_command_inputs(self):
        name = cache.RUNS[0]
        root = cache.origins.BASE / name
        tree = {}
        def put(leaf, doc):
            tree[leaf] = retry.Entry(0o600, 0, retry.encode(doc))
        put('result.json', {'status': 'failed', 'compile_only': True,
                            'recursive_kernel_checked': False, 'compiled_modules': ['Keep'],
                            'commands': [{'receipt': str(root / 'command')}],
                            'reused_modules': ['Dup', 'Dep']})
        put('command', {'status': 'command_failed', 'inputs': {str(root / 'Dep.vo'): self.key},
                        'expected_outputs': [str(root / 'Failed.vo')]})
        for module in ('Dup', 'Dep'):
            put('compiled/' + module + '.json', {'kind': 'reused_successful_linux_compile',
                                                  'module': module, 'object_sha256': self.key})
        self.assertEqual(cache.select(name, tree), self.candidates)
        with self.assertRaisesRegex(ValueError, 'not a failed'):
            cache.select(cache.origins.STARTUP, tree)
        put('compiled/Dup.json', {'kind': 'compiled'})
        with self.assertRaisesRegex(ValueError, 'unexpected copy'):
            cache.select(name, tree)


if __name__ == '__main__':
    unittest.main()
