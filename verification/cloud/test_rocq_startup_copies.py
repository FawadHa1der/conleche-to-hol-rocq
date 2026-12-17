"""Synthetic cache tests. No live proof inputs or evidence."""
import os
import argparse
import contextlib
import io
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

    def test_disjoint_pins_and_earlier_retries(self):
        self.assertEqual((len(cache.RUNS),len(cache.BRANCHES),len(cache.HISTORY)), (11,18,7))
        self.assertEqual(cache.archive_pins('startup'), cache.origins.startup_archives())
        names = set()
        for batch, runs in cache.BATCHES.items():
            self.assertTrue(names.isdisjoint(runs))
            names.update(runs)
            pins = cache.archive_pins(batch)
            for name in runs:
                self.assertFalse(name.startswith(('agua-open-', 'agua-concrete-', 'agua-pin-')))
                ext = 'build.tar.gz' if batch in cache.FULL_ARCHIVES else 'build.retry.xz'
                self.assertRegex(pins[name+'/'+ext], '^[a-f0-9]{64}$')
        self.assertTrue(names.isdisjoint([cache.origins.STARTUP, cache.origins.ORDERED,
                                          cache.origins.QUEUE, *cache.origins.AUDIT_ORIGINS]))
        for batch in ['branches', *cache.FULL_ARCHIVES]:
            with patch.dict(cache.PINS,{batch:'0'*64}), self.assertRaisesRegex(ValueError,'archive selection'):
                cache.archive_pins(batch)

    def test_batch_routes_preflight_and_index_separately(self):
        paths = []
        for batch in cache.BATCHES:
            extra = [] if batch=='startup' else ['--batch',batch]
            with patch('sys.argv',['cache','compact','--index-sha256',self.key,*extra]), \
                    patch.object(cache,'run') as run:
                cache.main()
                self.assertEqual([c.args[0].action for c in run.call_args_list],['check','compact'])
                self.assertEqual([c.args[0].batch for c in run.call_args_list],[batch]*2)
                self.assertEqual([c.args[0].index_sha256 for c in run.call_args_list],[self.key]*2)
                self.assertEqual(run.call_args_list[0].args[1], run.call_args_list[1].args[1])
                paths.append(run.call_args_list[0].args[1])
        self.assertEqual(len(set(paths)),len(cache.BATCHES))
        self.assertEqual(paths[0],cache.STORE)

    def test_full_archive_metadata_precision_and_pinned_times(self):
        sec = 10**9
        tree = {'':retry.Entry(0o700,sec,None),'source':retry.Entry(0o440,2*sec+7500,b'proof')}
        actual = {'':retry.Entry(0o700,sec+7654321,None),
                  'source':retry.Entry(0o440,2*sec+7580,b'proof')}
        saved = cache.history_times(tree,actual,'save')
        self.assertEqual(saved['root_ns'],actual[''].mtime)
        cache.history_times(tree,actual,'compact',saved)
        root = dict(actual)
        root[''] = retry.Entry(0o700,4*sec,None)
        with self.assertRaisesRegex(ValueError,'historical tree'):
            cache.history_times(tree,root,'compact',saved)
        cache.history_times(tree,root,'restore',saved)
        for replacement in [retry.Entry(0o400,2*sec+7580,b'proof'),retry.Entry(0o440,2*sec+7580,b'other'),
                            retry.Entry(0o440,2*sec+7581,b'proof'),retry.Entry(0o440,3*sec,b'proof')]:
            with self.assertRaises(ValueError):
                cache.history_times(tree,dict(actual,source=replacement),'restore',saved)
        with self.assertRaisesRegex(ValueError,'paths'):
            cache.history_times(tree,dict(actual,extra=tree['source']),'save')

    def test_main_closed_exact_members_and_pins(self):
        batch = 'main-closed'
        self.assertEqual(cache.BATCHES[batch], ('main-stop-race-v2', 'main-stop-install-drain-v1',
                                                 'agua-pending-verdict-v5'))
        pins = cache.archive_pins(batch)
        self.assertEqual(set(pins), {name + '/build.tar.gz' for name in cache.MAIN_CLOSED})
        for name in cache.MAIN_CLOSED:
            with patch.object(retry, 'read_base', return_value=(name, {})) as load, \
                    patch.object(retry, 'validate'), patch.object(cache, 'pinned_file', return_value=b'raw') as read:
                cache.archived(None, pins, name, read)
                key = name + '/build.tar.gz'
                read.assert_called_once_with(cache.origins.EV / key, pins[key])
                load.assert_called_once_with(b'raw')

    def test_main_closed_external_command_object_rejected(self):
        race, drain, verdict = cache.MAIN_CLOSED
        path = cache.origins.BASE / drain
        def entry(doc):
            return retry.Entry(0o600, 0, retry.encode(doc))
        tree = {'result.json':entry(dict(status='failed', compile_only=True, recursive_kernel_checked=False,
                                    commands=[dict(receipt=str(path/'receipt'))], reused_modules=[]))}
        for name in (race, verdict):
            for inputs, outputs in [({str(cache.origins.BASE/name/'Dep.vo'):self.key}, []),
                                    ({}, [str(cache.origins.BASE/name/'Target.vo')])]:
                tree['receipt'] = entry(dict(inputs=inputs, expected_outputs=outputs))
                with self.assertRaisesRegex(ValueError, 'external command object'):
                    cache.select(drain, tree, 'main-closed')

    def test_main_closed_full_archive_restore(self):
        self.fixture_round_trip('main-closed')

    def test_private_round_trip_both_new_batches(self):
        for batch in ('branches','history'):
            with self.subTest(batch=batch):
                self.fixture_round_trip(batch)

    def fixture_round_trip(self,batch):
        name = cache.BATCHES[batch][0]
        build, store = self.folder/name, self.folder/(batch+'-cache')
        build.mkdir()
        (build/'compiled').mkdir()
        command = build/'failed.json'
        def save(path,doc):
            path.write_bytes(retry.encode(doc))
        save(command, dict(inputs={str(build/'Keep.vo'):self.key},expected_outputs=[str(build/'Out.vo')]))
        result = dict(status='failed',compile_only=True,recursive_kernel_checked=False,
                      compiled_modules=['New'], reused_modules=['Keep','Dup','Out'],
                      commands=[dict(receipt=str(command))])
        save(build/'result.json',result)
        for module in ('Keep','Dup','Out','New'):
            (build/(module+'.vo')).write_bytes(self.payload)
            kind = 'compiled' if module=='New' else 'reused_successful_linux_compile'
            save(build/'compiled'/(module+'.json'),dict(module=module,kind=kind,object_sha256=self.key))
        # Private fixture only. Substitute archive and validation to exercise
        # the complete live inventory, save, interrupted recovery and checks.
        tree, expected = retry.scan(build,objects=True)
        for wrongly in [cache.origins.ORDERED,cache.origins.STARTUP]:
            with self.assertRaisesRegex(ValueError,'not a failed'):
                cache.select(wrongly,tree,batch)
        with patch.object(cache.origins,'BASE',self.folder), patch.dict(cache.BATCHES,{batch:(name,)}), \
                patch.object(cache,'archive_pins',return_value={}), patch.object(cache,'archived',return_value=tree), \
                patch.object(retry,'read_base',return_value=('base',{})), \
                patch.object(retry,'read_path',side_effect=lambda p,h:p.read_bytes() if p.name=='index.json' else b''), \
                patch.object(retry,'validate') as validate, contextlib.redirect_stdout(io.StringIO()):
            def run(action,checksum=None):
                cache.run(argparse.Namespace(action=action,index_sha256=checksum,batch=batch),store)
            run('save')
            raw = (store/'index.json').read_bytes()
            index = retry.parse(raw)
            self.assertEqual(set(index[name]), {'Dup.vo'})
            self.assertEqual('times' in index,batch in cache.FULL_ARCHIVES)
            for action in ('check','compact','check','restore','restore'):
                run(action,retry.digest(raw))
                self.assertEqual(validate.call_args.args[2],expected)
                if action == 'compact':
                    self.assertFalse((build/'Dup.vo').exists())
                    for m in ('New','Keep','Out'):
                        self.assertEqual((build/(m+'.vo')).read_bytes(), self.payload)
            self.assertEqual(retry.scan(build,objects=True),(tree,expected))


if __name__ == '__main__':
    unittest.main()
