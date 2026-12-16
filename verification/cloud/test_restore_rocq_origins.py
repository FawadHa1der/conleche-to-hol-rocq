"""Synthetic archive and marker checks without invoking Rocq."""
import io
import errno
import json
from pathlib import Path
import tarfile
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
import restore_rocq_origins as r


class TestRestore(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory(dir=r.BASE)
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.stage = self.root / 'stage'
        self.stage.mkdir()

    def shared_fixture(self):
        self.base = self.root / 'base'
        for folder in (self.base / 'shared', self.stage / 'shared', self.stage / 'other'):
            folder.mkdir(parents=True)
            (folder / 'proof').write_bytes(b'receipt')

    def install(self):
        with patch.object(r, 'BASE', self.base):
            r.install_origins(self.stage, {'shared', 'other'}, {'shared'})

    def test_shared_matches_no_overwrite(self):
        self.shared_fixture()
        existing = self.base / 'shared/proof'
        inode = existing.stat().st_ino
        self.install()
        self.assertEqual(existing.stat().st_ino, inode)
        self.assertEqual((self.base / 'other/proof').read_bytes(), b'receipt')

    def test_shared_conflict_prevents_other_move(self):
        self.shared_fixture()
        (self.base / 'shared/proof').write_bytes(b'changed')
        with self.assertRaisesRegex(ValueError, 'conflicting shared origin'):
            self.install()
        self.assertFalse((self.base / 'other').exists())

    def test_shared_symlink_prevents_other_move(self):
        self.shared_fixture()
        proof = self.base / 'shared/proof'
        proof.rename(proof.with_suffix('.old'))
        proof.symlink_to('proof.old')
        with self.assertRaisesRegex(ValueError, 'conflicting shared origin'):
            self.install()
        self.assertFalse((self.base / 'other').exists())

    def test_other_destination_still_refused(self):
        self.shared_fixture()
        (self.base / 'other').mkdir()
        with self.assertRaisesRegex(ValueError, 'destination exists'):
            self.install()

    def archive(self, files):
        p = self.root / 'archive.tar.gz'
        with tarfile.open(p, mode='w:gz') as a:
            for name, item in files:
                t = tarfile.TarInfo(name)
                if type(item) == bytes:
                    t.size = len(item)
                    a.addfile(t, io.BytesIO(item))
                else:
                    t.type = item[0]
                    t.linkname = item[1]
                    a.addfile(t)
        return [p], r.sha(p)

    def test_changes_refused(self):
        paths, _ = self.archive([('foo/a', b'data')])
        with self.assertRaises(ValueError):
            r.unpack(self.stage, 'known', 'foo', paths, '0'*64)

    def test_traversal(self):
        for name in ('/tmp/traversal', 'foo/../../bad', 'foo/../bad', 'foo//bad', 'foo/./bad'):
            with self.assertRaises(ValueError):
                r.unpack(self.stage,'known','foo',*self.archive([(name,b'data')]))
        self.assertFalse((self.root/'bad').exists())

    def test_links_rejected(self):
        for kind in (tarfile.LNKTYPE, tarfile.SYMTYPE):
            with self.assertRaises(ValueError):
                r.unpack(self.stage,'known','foo',*self.archive([('foo/a',(kind,'/tmp/bad'))]))

    def test_duplicates_rejected(self):
        with self.assertRaises(FileExistsError):
            r.unpack(self.stage,'known','foo',*self.archive([('foo/q', b'first'), ('foo/q', b'other')]))
        self.assertEqual((self.stage/'known/q').read_bytes(), b'first')

    def test_split_archive_and_root_filter(self):
        paths, h = self.archive([('other/q', b'ignored'), ('foo/folder/app.py', b'raise Exception()')])
        data = paths[0].read_bytes()
        for i in range(2):
            (self.root/f'p{i}').write_bytes(data[:7] if i==0 else data[7:])
        r.unpack(self.stage, 'known', 'foo', [self.root/'p0', self.root/'p1'], h)
        self.assertEqual((self.stage/'known/folder/app.py').read_bytes(), b'raise Exception()')
        self.assertFalse((self.stage/'known/q').exists())

    def test_bad_name_rejected(self):
        with self.assertRaises(ValueError):
            r.unpack(self.stage, 'known', 'foo', *self.archive([('bar/a', b'bad')]))

    def test_no_directory_prefix(self):
        r.unpack(self.stage, 'known', None, *self.archive([('A.v', b'code'), ('folder/q', b'log')]))
        self.assertEqual((self.stage/'known/A.v').read_bytes(), b'code')
        self.assertEqual((self.stage/'known/folder/q').read_bytes(), b'log')

    def lineage(self, wrong=False, omit=False):
        src, obj = b'proof source', b'opaque serialized object'
        sd, od = r.digest(src),r.digest(obj)
        old = r.BASE / 'old'
        receipt = dict(cwd=str(old),inputs={str(old/'A.v'):sd, str(old/'identity.json'):r.digest(b'{}')},
                       outputs={str(old/'A.vo'):od},evidence_files={'command.log':r.digest(b'child log')})
        raw = json.dumps(receipt).encode()
        marker = dict(source_sha256=sd,object_sha256=od,
                      original_compile_receipt=dict(receipt=str(old/'evidence/receipt.json'),receipt_sha256=r.digest(raw)))
        modules = dict(modules=dict(A=dict(sha256=sd)))
        for name in ('old','retry'):
            d = self.stage/name
            d.mkdir()
            (d/'source-plan.json').write_text(json.dumps(modules))
            if name != 'old' or not omit:
                (d/'identity.json').write_text('{}')
        d=self.stage/'old'
        (d/'evidence').mkdir()
        (d/'evidence/receipt.json').write_bytes(raw)
        (d/'evidence/command.log').write_bytes(b'child log')
        (d/'A.vo').write_bytes(b'corrupt' if wrong else obj)
        d=self.stage/'retry'
        (d/'compiled').mkdir()
        (d/'compiled/A.json').write_text(json.dumps(marker))
        (d/'A.v').write_bytes(src)
        return src,obj

    def test_promote_omitted_object(self):
        src,obj=self.lineage()
        r.verify_inputs(self.stage, ['retry'])
        self.assertEqual((self.stage/'old/A.v').read_bytes(),src)
        self.assertEqual((self.stage/'retry/A.vo').read_bytes(),obj)
        self.assertFalse((self.stage/'retry/A.vo').samefile(self.stage/'old/A.vo'))

    def test_trial_shares_only_missing_data(self):
        self.lineage()
        r.verify_inputs(self.stage, ['retry'], trial=True)
        for name in ('A.v', 'A.vo'):
            self.assertTrue((self.stage/'retry'/name).samefile(self.stage/'old'/name))
        self.assertFalse((self.stage/'retry/identity.json').samefile(self.stage/'old/identity.json'))

    def test_trial_fallback_when_links_unavailable(self):
        src, obj = self.lineage()
        with patch.object(Path, 'hardlink_to', side_effect=OSError(errno.EXDEV, 'cross-device')):
            r.verify_inputs(self.stage, ['retry'], trial=True)
        self.assertEqual((self.stage/'retry/A.vo').read_bytes(), obj)
        self.assertEqual((self.stage/'old/A.v').read_bytes(), src)

    def test_trial_does_not_mask_link_errors(self):
        self.lineage()
        with patch.object(Path, 'hardlink_to', side_effect=FileExistsError()):
            with self.assertRaises(FileExistsError):
                r.verify_inputs(self.stage, ['retry'], trial=True)

    def test_trial_rejects_symlink_source(self):
        _, obj = self.lineage()
        data = self.stage/'old/A.vo'
        data.rename(self.root/'object')
        data.symlink_to(self.root/'object')
        with self.assertRaises(ValueError):
            r.verify_inputs(self.stage, ['retry'], trial=True)
        self.assertFalse((self.stage/'retry/A.vo').exists())
        self.assertEqual((self.root/'object').read_bytes(), obj)

    def other_retry(self, mutate):
        self.lineage()
        src, dst = self.stage/'retry', self.stage/'again'
        (dst/'compiled').mkdir(parents=True)
        (dst/'source-plan.json').write_bytes((src/'source-plan.json').read_bytes())
        marker = json.loads((src/'compiled/A.json').read_bytes())
        mutate(dst, marker)
        (dst/'compiled/A.json').write_text(json.dumps(marker))

    def test_trial_checks_shared_receipt_once(self):
        self.other_retry(lambda *args: None)
        reads = []
        read = Path.read_bytes
        def counted(path):
            if path.name == 'receipt.json':
                reads.append(path)
            return read(path)
        with patch.object(Path, 'read_bytes', counted):
            r.verify_inputs(self.stage, ['retry','again'], trial=True)
        self.assertEqual(reads, [self.stage/'old/evidence/receipt.json'])

    def test_shared_receipt_still_binds_each_marker(self):
        def corrupt(dst, marker):
            marker['original_compile_receipt']['receipt_sha256'] = '0' * 64
        self.other_retry(corrupt)
        with self.assertRaises(ValueError):
            r.verify_inputs(self.stage, ['retry','again'], trial=True)

    def test_shared_receipt_still_binds_each_output(self):
        def corrupt(dst, marker):
            (dst/'A.vo').write_bytes(b'other')
            marker['object_sha256'] = r.digest(b'other')
        self.other_retry(corrupt)
        with self.assertRaises(ValueError):
            r.verify_inputs(self.stage, ['retry','again'], trial=True)

    def test_shared_receipt_still_binds_each_source(self):
        def corrupt(dst, marker):
            (dst/'A.v').write_bytes(b'changed source')
            marker['source_sha256'] = new = r.digest(b'changed source')
            (dst/'source-plan.json').write_text(json.dumps({'modules': {'A': {'sha256': new}}}))
        self.other_retry(corrupt)
        with self.assertRaisesRegex(ValueError, 'compiler source differs'):
            r.verify_inputs(self.stage, ['retry','again'], trial=True)

    def test_missing_control_not_promoted(self):
        self.lineage(omit=True)
        with self.assertRaises((FileNotFoundError,ValueError)):
            r.verify_inputs(self.stage, ['retry'])
        self.assertFalse((self.stage/'old/identity.json').exists())

    def test_corrupt_object(self):
        self.lineage(wrong=True)
        with self.assertRaises((FileNotFoundError,ValueError)):
            r.verify_inputs(self.stage, ['retry'])
        self.assertFalse((self.stage/'retry/A.vo').exists())

    def test_shared_extra_marker_prevents_other_move(self):
        self.shared_fixture()
        for root in (self.stage, self.base):
            (root/'shared/compiled').mkdir()
        (self.base/'shared/compiled/Unattempted.json').write_bytes(b'{}')
        with self.assertRaisesRegex(ValueError, 'shared marker inventory'):
            self.install()
        self.assertFalse((self.base/'other').exists())

    def test_ordered_catalog_and_origin_order(self):
        files = r.ordered_archives()
        self.assertEqual(len(files), 20)
        self.assertTrue(files.keys().isdisjoint(r.queue_archives() | r.audit_archives()))
        known = {*r.AUDIT_ORIGINS, r.DRAIN, 'agua-checker-reset-guards-v12'}
        for name, parents in r.ORDERED_PARENTS.items():
            self.assertLessEqual(set(parents), known)
            self.assertNotIn(name, known)
            for filename in ('build.retry.xz', 'new-compiler-outputs.tar.gz'):
                self.assertRegex(files[name+'/'+filename], '^[0-9a-f]{64}$')
            known.add(name)
        self.assertEqual(list(r.ORDERED_PARENTS)[-1], r.ORDERED)
        self.assertEqual(r.sha(r.EV/'agua-ordered-audit-v1/delta.json'), r.ORDERED_DELTA)

    def test_ordered_sidecars_bound_independently(self):
        for name in r.ORDERED_PARENTS:
            (self.root/name).mkdir()
            for filename in ('archive.json', 'new-compiler-outputs.tar.gz.sha256'):
                (self.root/name/filename).write_bytes((r.EV/name/filename).read_bytes())
        with patch.object(r, 'EV', self.root):
            r.ordered_archives()
            for filename, bad in [('archive.json', json.dumps({'archive_sha256':'1'*64})),
                                  ('new-compiler-outputs.tar.gz.sha256', '0'*64)]:
                path = self.root/r.READ2/filename
                original = path.read_bytes()
                path.write_text(bad)
                with self.assertRaisesRegex(ValueError, 'different ordered archive catalog'):
                    r.ordered_archives()
                path.write_bytes(original)

    def test_ordered_main_rejected(self):
        from contextlib import redirect_stderr
        with patch('sys.argv', ['restore', 'main', '--ordered']), redirect_stderr(io.StringIO()), \
                self.assertRaises(SystemExit) as result:
            r.main()
        self.assertEqual(result.exception.code, 2)

    def test_startup_catalog_and_copy_only_stop(self):
        files = r.startup_archives()
        self.assertEqual(len(files), 23)
        self.assertTrue(files.keys().isdisjoint(r.queue_archives() | r.audit_archives() | r.ordered_archives()))
        runs = r.STARTUP_RUNS
        self.assertEqual(list(r.STARTUP_PARENTS), runs)
        self.assertEqual(r.STARTUP_PARENTS[runs[4]], r.STARTUP_PARENTS[runs[5]])
        self.assertEqual(r.STARTUP_PARENTS[r.STARTUP], (runs[10],))
        known = set(r.STARTUP_BASE)
        for name, parents in r.STARTUP_PARENTS.items():
            self.assertLessEqual(set(parents), known)
            known.add(name)
            (self.root/name).mkdir()
            for file in ('archive.json', 'new-compiler-outputs.tar.gz.sha256'):
                if file == 'archive.json' or name != runs[4]:
                    (self.root/name/file).write_bytes((r.EV/name/file).read_bytes())
        with patch.object(r, 'EV', self.root):
            self.assertEqual(r.startup_archives(), files)
            (self.root/runs[4]/'new-compiler-outputs.tar.gz').write_bytes(b'not expected')
            with self.assertRaisesRegex(ValueError, 'unexpected compiler archive'):
                r.startup_archives()
            (self.root/runs[4]/'new-compiler-outputs.tar.gz').rename(self.root/'extra')
            (self.root/runs[4]/'archive.json').write_text(json.dumps(dict(new=0, archive_sha256='1'*64)))
            with self.assertRaisesRegex(ValueError, 'different startup archive catalog'):
                r.startup_archives()

    def test_startup_main_rejected(self):
        from contextlib import redirect_stderr
        with patch('sys.argv', ['restore', 'main', '--startup']), redirect_stderr(io.StringIO()), \
                self.assertRaises(SystemExit) as result:
            r.main()
        self.assertEqual(result.exception.code, 2)

    def test_startup_only_new_origin_is_final(self):
        self.check_ordered_routing(startup=True)

    def test_ordered_main_and_audit_archive_routing(self):
        self.check_ordered_routing(startup=False)

    def check_ordered_routing(self, startup):
        from contextlib import redirect_stdout
        compact = r.queue_archives() | r.audit_archives() | r.ordered_archives()
        if startup:
            compact.update(r.startup_archives())
        main = [*r.standard('main'), *r.continuation_main()]
        def staged(stage, files):
            self.assertEqual(files, compact)
            for name in (r.DRIVER, r.LINKED, 'linux-x64artifact-v1', *{k.split('/')[0] for k in files}):
                (stage/name).mkdir()
            return ['Linked']
        def unpack(stage, name, *unused):
            (stage/name).mkdir(exist_ok=True)
        workers = {r.DRAIN:['Drained'], r.WORKERS[0]:['Race']}
        option = '--startup' if startup else '--ordered'
        with patch('sys.argv', ['restore','agua',option,'--restore']), redirect_stdout(io.StringIO()), \
                patch.multiple(r, BASE=self.root, RETRIES=[], SOURCES=[], special=lambda group: [],
                    standard=lambda group: main if group=='main' else [], continuation_agua=lambda: [],
                    continuation_main=lambda: [], x64_evidence=lambda stage: None, restore_batches=lambda stage: [],
                    worker_origins=lambda stage: workers.copy(), unpack=unpack,
                    return_origin=lambda stage: 'return', queue_inputs=staged), \
                patch.object(r,'audit_inputs') as audit, patch.object(r,'ordered_inputs') as ordered, \
                patch.object(r,'startup_inputs') as loaded, \
                patch.object(r,'verify_inputs') as verify, patch.object(r,'install_origins') as install:
            r.main()
            audit.assert_called_once()
            ordered.assert_called_once()
            _, targets, _, prefixes = verify.call_args.args
            self.assertEqual(loaded.call_count, int(startup))
            self.assertEqual(targets[int(startup):int(startup)+2], [r.ORDERED, r.AUDIT_LINKED])
            self.assertEqual([n for n in targets if n in r.STARTUP_PARENTS], [r.STARTUP] if startup else [])
            self.assertTrue(set(workers).issubset(targets))
            self.assertEqual({n:prefixes[n] for n in workers}, workers)
            self.assertEqual(set(targets) & r.ORDERED_PARENTS.keys(), {r.ORDERED})
            _, names, shared = install.call_args.args
            self.assertTrue(set(workers).issubset(names))
            self.assertEqual(names - shared, set(r.STARTUP_PARENTS if startup else r.ORDERED_PARENTS))
            (self.root/(r.STARTUP_RUNS[4] if startup else r.READ2)).mkdir()
            with self.assertRaisesRegex(ValueError, 'destination exists'):
                r.main()
            install.assert_called_once()

    def test_ordered_final_cannot_be_interrupted(self):
        self.check_final_compiler(r.ORDERED, 'ordered')

    def test_startup_final_cannot_be_interrupted(self):
        self.check_final_compiler(r.STARTUP, 'startup')

    def check_final_compiler(self, name, label):
        parent, build = self.audit_fixture()
        final = build.rename(self.stage/name)
        receipt = final/'compiled/New.json'
        receipt.write_text(receipt.read_text().replace(build.name, final.name))
        result = json.loads((final/'result.json').read_bytes())
        r.audit_compiles(self.stage, final.name, [parent.name])
        for update in [dict(status='failed'), dict(blocked_modules={'Later':['Unknown']}),
                       dict(recursive_kernel_checked=True), dict(full_port_complete=True), dict(compile_only=False)]:
            (final/'result.json').write_text(json.dumps(result | update))
            with self.assertRaisesRegex(ValueError, 'incomplete ' + label + ' compiler origin'):
                r.audit_compiles(self.stage, final.name, [parent.name])

    def test_startup_compiler_lineage(self):
        from contextlib import redirect_stdout
        rows = self.root/'agua-elf-request-rows-v1/plan.json'
        rows.parent.mkdir()
        rows.write_bytes(b'rows')
        runs = r.STARTUP_RUNS
        level = 'AguaLPendingPersistentLevel'
        modules = [level] + [f'X{i}' for i in range(1,3826)]
        (self.stage/r.STARTUP).mkdir()
        (self.stage/r.STARTUP/'source-plan.json').write_text(json.dumps(dict(modules=dict.fromkeys(modules))))
        results = {n:dict(compiled_modules=[]) for n in runs}
        results[runs[1]]['compiled_modules'] = [level]
        results[runs[2]]['compiled_modules'] = modules[:163]
        results[r.STARTUP]['reused_modules'] = modules
        def identity(folder, module):
            owner = runs[1] if folder.name == runs[1] else runs[2]
            return (owner, module, {}, str(r.BASE/owner/'evidence/run/receipt.json'), 'hash')
        with patch.object(r,'EV',self.root), patch.object(r,'delta_plan') as plans, \
                patch.object(r,'audit_compiles', side_effect=lambda stage,n,p: results[n]) as checked, \
                patch.object(r,'compile_id',side_effect=identity) as ids, redirect_stdout(io.StringIO()):
            r.startup_inputs(self.stage)
            self.assertEqual([c.args[1:] for c in checked.call_args_list], list(r.STARTUP_PARENTS.items()))
            self.assertEqual([c.args for c in plans.call_args_list], [(self.stage/n,b'rows') for n in runs])
            ids.side_effect = lambda folder,m: identity(self.stage/runs[1],m) if (
                m == level and folder.name == r.STARTUP) else identity(folder,m)
            with self.assertRaisesRegex(ValueError, 'different startup compiler receipt'):
                r.startup_inputs(self.stage)
            ids.side_effect = identity
            for new, error in [([], 'coverage'), ([level, 'X1'], 'unexpected duplicate')]:
                results[runs[1]]['compiled_modules'] = new
                with self.assertRaisesRegex(ValueError, error):
                    r.startup_inputs(self.stage)
            results[runs[1]]['compiled_modules'] = [level]
            results[r.STARTUP]['reused_modules'] = modules[:-1] + ['Different']
            with self.assertRaisesRegex(ValueError, 'coverage'):
                r.startup_inputs(self.stage)

    def test_ordered_partial_receipts_and_audit_union(self):
        from contextlib import redirect_stdout
        from types import SimpleNamespace
        rows = self.root/'agua-elf-request-rows-v1/plan.json'
        rows.parent.mkdir()
        rows.write_bytes(b'rows')
        delta = self.root/'agua-ordered-audit-v1/delta.json'
        delta.parent.mkdir()
        delta.write_bytes(b'{}')
        modules = {str(i):i for i in range(6002)}
        targets = list(modules)[:57]
        plans = [dict(modules={k:v for k,v in modules.items() if v < 5982}, targets=targets[:9]),
                 dict(modules=modules.copy(), targets=targets[9:29]),
                 dict(modules=modules.copy(), targets=targets[29:])]
        for name, plan in zip((r.ORDERED, *r.AUDIT_ORIGINS), plans):
            (self.stage/name).mkdir()
            (self.stage/name/'source-plan.json').write_text(json.dumps(plan))
        combined = dict(modules=modules, targets=targets)
        def unpack(base, change):
            self.assertEqual(base,b'rows')
            return json.dumps(combined).encode(), b'{}'
        rows_by_build = {n:dict(compiled_modules=[str(i)]) for i,n in enumerate(r.ORDERED_PARENTS)}
        rows_by_build[r.ORDERED].update(compiled_modules=list(map(str,range(9,146))),
                                        reused_modules=list(map(str,range(9))) + list(map(str,range(146,5982))))
        def compile_run(stage, n, parents):
            return rows_by_build[n]
        def identity(folder, m):
            return (m,'obj',{},'receipt','sha')
        with patch.object(r, 'EV', self.root), patch.object(r, 'ORDERED_DELTA', r.sha(delta)), \
                patch.dict('sys.modules', rocq_plan_delta=SimpleNamespace(unpack=unpack)), \
                patch.object(r, 'delta_plan') as plan, patch.object(r,'compile_id',side_effect=identity) as ids, \
                patch.object(r, 'audit_compiles', side_effect=compile_run) as checked, redirect_stdout(io.StringIO()):
            r.ordered_inputs(self.stage)
            self.assertEqual([c.args[1:] for c in checked.call_args_list], list(r.ORDERED_PARENTS.items()))
            self.assertEqual([c.args for c in plan.call_args_list], [(self.stage/n,b'rows') for n in r.ORDERED_PARENTS])
            ids.side_effect = lambda folder,m: ((m,'obj',{},'receipt','changed')
                                                  if folder.name==r.READ1 else identity(folder,m))
            with self.assertRaisesRegex(ValueError, 'different ordered compiler receipt'):
                r.ordered_inputs(self.stage)
            ids.side_effect = identity
            first = rows_by_build[r.ORDERED_FIRST]['compiled_modules']
            for replacement, error in [([], 'coverage'), (['6001'], 'coverage'), (['1'],'duplicate ordered compile')]:
                rows_by_build[r.ORDERED_FIRST]['compiled_modules'] = replacement
                with self.assertRaisesRegex(ValueError, error):
                    r.ordered_inputs(self.stage)
            rows_by_build[r.ORDERED_FIRST]['compiled_modules'] = first
            combined['targets'].reverse()
            with self.assertRaisesRegex(ValueError, 'different audit selection'):
                r.ordered_inputs(self.stage)
            combined['targets'].reverse()
            # Map v4 alone cannot fill an omitted module in the two inputs
            # used to launch the ordered audit.
            del plans[1]['modules']['6001']
            (self.stage/r.AUDIT_LINKED/'source-plan.json').write_text(json.dumps(plans[1]))
            with self.assertRaisesRegex(ValueError, 'incomplete ordered audit pair'):
                r.ordered_inputs(self.stage)
            delta.write_bytes(b'{} ')
            with self.assertRaisesRegex(ValueError, 'different ordered plan delta'):
                r.ordered_inputs(self.stage)

    def test_audit_catalog_is_separate(self):
        archives = r.audit_archives()
        self.assertEqual(len(archives), 8)
        self.assertTrue(set(archives).isdisjoint(r.queue_archives()))
        for build in r.AUDIT_PARENTS:
            for f in ('build.retry.xz', 'new-compiler-outputs.tar.gz'):
                self.assertRegex(archives[build + '/' + f], '^[0-9a-f]{64}$')
        self.assertEqual(r.sha(r.EV/'agua-linked-audit-v1/delta.json'), r.AUDIT_DELTA)

    def test_audit_bad_archive_sidecar(self):
        for name in r.AUDIT_PARENTS:
            (self.root/name).mkdir()
            (self.root/name/'archive.json').write_text(json.dumps({'archive_sha256':'0'*64}))
            (self.root/name/'new-compiler-outputs.tar.gz.sha256').write_text('1'*64)
        with patch.object(r, 'EV', self.root), self.assertRaisesRegex(ValueError, 'audit archive catalog'):
            r.audit_archives()

    def test_audit_main_rejected(self):
        from contextlib import redirect_stderr
        with patch('sys.argv', ['restore', 'main', '--audit']), redirect_stderr(io.StringIO()), \
                self.assertRaises(SystemExit) as result:
            r.main()
        self.assertEqual(result.exception.code, 2)

    def test_audit_is_optional_for_linked(self):
        from contextlib import ExitStack, redirect_stdout
        queue = {'queue/build.retry.xz': 'queue digest'}
        extra = {n + '/build.retry.xz': 'pinned' for n in r.AUDIT_PARENTS}
        for audit in (False, True):
            with self.subTest(audit=audit), ExitStack() as context:
                def staged(stage, archives):
                    self.assertEqual(archives, queue | extra if audit else queue)
                    for name in (r.DRIVER, r.LINKED, 'queue', 'linux-x64artifact-v1',
                                 *(r.AUDIT_PARENTS if audit else ())):
                        (stage/name).mkdir()
                    return ['A']
                context.enter_context(patch('sys.argv', ['restore', 'agua', '--audit' if audit else '--linked']))
                context.enter_context(redirect_stdout(io.StringIO()))
                context.enter_context(patch.multiple(r, BASE=self.root, RETRIES=[], SOURCES=[],
                    standard=lambda group: [], special=lambda group: [], continuation_agua=lambda: [],
                    x64_evidence=lambda stage: None, restore_batches=lambda stage: [],
                    return_origin=lambda stage: 'return', queue_archives=lambda: queue.copy(), queue_inputs=staged))
                catalog = context.enter_context(patch.object(r, 'audit_archives', return_value=extra))
                inputs = context.enter_context(patch.object(r, 'audit_inputs'))
                verify = context.enter_context(patch.object(r, 'verify_inputs'))
                r.main()
                self.assertEqual(catalog.call_count, int(audit))
                self.assertEqual(inputs.call_count, int(audit))
                targets = verify.call_args.args[1]
                self.assertEqual(set(targets) & r.AUDIT_PARENTS.keys(), set(r.AUDIT_ORIGINS) if audit else set())
                self.assertIn(r.LINKED, targets)

    def test_audit_exact_source_union_and_order(self):
        linked = dict(modules={'A':1, 'B':2}, targets=['B', 'A'])
        mixed = dict(modules={'A':1, 'C':3}, targets=['A', 'C'])
        union = dict(modules={'A':1, 'B':2, 'C':3}, targets=['B','A','C'])
        r.audit_selection([linked, mixed], union)
        for bad in [linked, mixed, dict(union, targets=['A','B','C']),
                    dict(union, modules={'A':1,'B':2,'C':4})]:
            with self.assertRaisesRegex(ValueError, 'audit selection'):
                r.audit_selection([linked, mixed], bad)
        with self.assertRaisesRegex(ValueError, 'shared audit entries'):
            r.audit_selection([linked, dict(mixed, modules={'A':0, 'C':3})], union)

    def audit_fixture(self):
        parent = self.stage/r.LINKED
        build = self.stage/r.AUDIT_LINKED
        for folder in (parent, build):
            (folder/'compiled').mkdir(parents=True)
        (parent/'identity.json').write_bytes(b'original identity')
        origin = dict(path=str(r.BASE/r.LINKED), identity_sha256=r.sha(parent/'identity.json'))
        (build/'identity.json').write_text(json.dumps({'origins':[origin]}))
        result = dict(status='compiled_diagnostic_not_kernel_checked', compiled_modules=['New'],
                      reused_modules=['A'], failed_modules={}, blocked_modules={}, compile_only=True,
                      recursive_kernel_checked=False, proof_acceptance=False, full_port_complete=False)
        (build/'result.json').write_text(json.dumps(result))
        ref = dict(receipt=str(r.BASE/r.LINKED/'evidence/run/receipt.json'), receipt_sha256='original')
        marker = dict(module='A', source_sha256='source', object_sha256='object', dependencies={},
                      proof_acceptance=False, full_port_complete=False)
        previous = parent/'compiled/A.json'
        previous.write_text(json.dumps(dict(marker,kind='compiled',**ref)))
        copied = dict(marker, kind='reused_successful_linux_compile', original_compile_receipt=ref,
                      origin_marker=dict(path=str(r.BASE/r.LINKED/'compiled/A.json'),sha256=r.sha(previous)))
        (build/'compiled/A.json').write_text(json.dumps(copied))
        (build/'New.vo').write_bytes(b'new')
        direct = dict(marker, module='New', kind='compiled', object_sha256=r.sha(build/'New.vo'),
                      receipt=str(r.BASE/build.name/'evidence/new/receipt.json'), receipt_sha256='new')
        (build/'compiled/New.json').write_text(json.dumps(direct))
        return parent, build

    def test_audit_reused_origin_and_hash(self):
        parent, build = self.audit_fixture()
        r.audit_compiles(self.stage, build.name, [parent.name])
        (parent/'compiled/A.json').write_text((parent/'compiled/A.json').read_text() + ' ')
        with self.assertRaisesRegex(ValueError, 'different reused marker'):
            r.audit_compiles(self.stage, build.name, [parent.name])
        (parent/'identity.json').write_bytes(b'changed identity')
        with self.assertRaisesRegex(ValueError, 'compiler origins'):
            r.audit_compiles(self.stage, build.name, [parent.name])

    def test_audit_missing_extra_or_modified_object(self):
        parent, build = self.audit_fixture()
        (build/'New.vo').write_bytes(b'wrong')
        with self.assertRaisesRegex(ValueError, 'changed new object'):
            r.audit_compiles(self.stage, build.name, [parent.name])
        (build/'New.vo').rename(build/'Wrong.vo')
        with self.assertRaisesRegex(ValueError, 'different new compiler outputs'):
            r.audit_compiles(self.stage, build.name, [parent.name])

    def test_audit_requires_successful_final_origins(self):
        parent, build = self.audit_fixture()
        result = json.loads((build/'result.json').read_bytes())
        for update in [dict(status='failed'), dict(blocked_modules={'B':['A']}),
                       dict(proof_acceptance=True), dict(recursive_kernel_checked=True)]:
            (build/'result.json').write_text(json.dumps(result | update))
            with self.assertRaisesRegex(ValueError, 'incomplete audit compiler origin'):
                r.audit_compiles(self.stage, build.name, [parent.name])

    def test_audit_routes_bases_and_checks_pinned_delta(self):
        from contextlib import redirect_stdout
        from types import SimpleNamespace
        ev = self.root/'evidence'
        for name, content in [('agua-elf-request-rows-v1', b'rows'),
                              ('agua-elf-print-request-v1', b'print')]:
            (ev/name).mkdir(parents=True)
            (ev/name/'plan.json').write_bytes(content)
        delta = ev/'agua-linked-audit-v1/delta.json'
        delta.parent.mkdir()
        delta.write_bytes(b'{}')
        for name in r.AUDIT_PARENTS:
            folder = self.stage/name
            (ev/name).mkdir()
            (ev/name/'delta.json').write_text(json.dumps(dict(build=name)))
            folder.mkdir()
            (folder/'source-plan.json').write_text(json.dumps(dict(modules={name:1}, targets=[name])))
            (folder/'source-pins.json').write_bytes(b'{}')
        def unpack(base, change):
            name = change.get('build')
            if name:
                self.assertEqual(base, b'rows' if name == r.AUDIT_LINKED else b'print')
                return (self.stage/name/'source-plan.json').read_bytes(), b'{}'
            self.assertEqual(base, b'rows')
            return json.dumps(dict(modules=dict.fromkeys(r.AUDIT_ORIGINS, 1),
                                   targets=list(r.AUDIT_ORIGINS))).encode(), b'{}'
        with patch.object(r, 'EV', ev), patch.object(r, 'AUDIT_DELTA', r.sha(delta)), \
                patch.dict('sys.modules', rocq_plan_delta=SimpleNamespace(unpack=unpack)), \
                patch.object(r, 'audit_compiles') as checked, redirect_stdout(io.StringIO()):
            r.audit_inputs(self.stage)
            self.assertEqual([c.args[1:] for c in checked.call_args_list], list(r.AUDIT_PARENTS.items()))
            delta.write_bytes(b'{} ')
            with self.assertRaisesRegex(ValueError, 'different audit plan delta'):
                r.audit_inputs(self.stage)
            (self.stage/r.AUDIT_PARTIAL/'source-pins.json').write_bytes(b'{} ')
            with self.assertRaisesRegex(ValueError, 'pins differ'):
                r.audit_inputs(self.stage)

    def test_queue_catalog(self):
        pins = r.queue_archives()
        self.assertEqual(len(pins), 34)
        names = {path.split('/')[0] for path in pins}
        self.assertEqual(len(names), 17)
        for name in names:
            self.assertIn(name + '/new-compiler-outputs.tar.gz', pins)
            self.assertEqual(sum(name + '/' + x in pins for x in ('build.tar.gz','build.retry.xz')), 1)
        self.assertIn(r.QUEUE + '/build.retry.xz', pins)

    def test_queue_catalog_tampering(self):
        with patch.object(r, 'EV', self.root / 'evidence'):
            (self.root / 'queue_origin_archives.json').write_text('{}')
            with self.assertRaisesRegex(ValueError, 'different queue archive catalog'):
                r.queue_archives()

    def test_linked_order_cannot_be_replaced(self):
        folder = self.stage / r.LINKED
        folder.mkdir()
        (folder / 'coqdep.json').write_bytes(b'{}')
        with self.assertRaisesRegex(ValueError, 'conflicting coqdep index'):
            r.driver_order(folder, expected=r.digest(b'{}'))

    def test_catalog_digest_and_paths(self):
        with patch.object(r, 'EV', Path(__file__).resolve().parent / 'evidence'):
            self.assertEqual(len(list(r.standard('main'))),16)
            self.assertEqual(len(list(r.standard('agua'))),33)
            continuation = list(r.continuation_agua())
            self.assertEqual(len(continuation), 50)
            self.assertEqual(len(list(r.continuation_main())), 9)
            self.assertEqual([name for name, *_ in continuation[3:27]],
                             [name for name in sorted(r.SOURCES) for _ in range(2)])
            self.assertEqual([(n, paths[0].name) for n, _, paths, _ in continuation[27:]],
                             sorted([(n, 'build.tar.gz') for n in r.RETURNS] +
                                    [(n, 'new-compiler-outputs.tar.gz') for n in r.RETURNS
                                     if n != 'agua-elf-output-local-v3']))
            self.assertEqual(r.RETURNS[-1], 'agua-elf-return-trace-v1')
            self.assertTrue(set(r.RETURNS) <= r.RETRY_COQDEP.keys())

    def test_changed_source_catalog(self):
        for name, _, paths, digest in r.continuation_agua():
            root = self.root / name
            root.mkdir(exist_ok=True)
            sidecar = root / (paths[0].name + '.sha256')
            sidecar.write_text(digest)
        sidecar.write_text('0' * 64)
        with patch.object(r, 'EV', self.root), self.assertRaisesRegex(ValueError, 'catalog mismatch'):
            list(r.continuation_agua())

    def test_delta_plan_matches_archived_bytes(self):
        from rocq_plan_delta import encode, pack
        folder = self.stage / 'trial'
        folder.mkdir()
        change = self.root / folder.name / 'delta.json'
        change.parent.mkdir()
        entry = dict(imports=[], sha256='1' * 64)
        original = dict(proof_acceptance=False, full_port_complete=False, order=['A'], targets=['A'],
                        module_count=1, modules=dict(A=entry))
        base = encode(original)
        updated = dict(entry, sha256='2' * 64)
        plan = encode(dict(original, modules=dict(A=updated)))
        pins = encode(dict(A=updated['sha256']))
        change.write_bytes(encode(pack(base, plan, pins)))
        staged = {'source-plan.json': plan, 'source-pins.json': pins}
        for name, data in staged.items():
            (folder / name).write_bytes(data)
        with patch.object(r, 'EV', self.root):
            r.delta_plan(folder, base)
            for name, data in staged.items():
                (folder / name).write_bytes(data + b' ')
                with self.assertRaisesRegex(ValueError, 'delta plan or pins'):
                    r.delta_plan(folder, base)
                (folder / name).write_bytes(data)
            change.write_bytes(encode(pack(base, base, encode(dict(A=entry['sha256'])))))
            with self.assertRaisesRegex(ValueError, 'delta plan or pins'):
                r.delta_plan(folder, base)

    def test_only_complete_return_origin(self):
        base = self.root / 'agua-elf-print-request-v1/plan.json'
        base.parent.mkdir()
        base.write_bytes(b'base')
        final = r.RETURNS[-1]
        result = self.stage / final / 'result.json'
        result.parent.mkdir()
        row = dict(status='compiled_diagnostic_not_kernel_checked',
                   failed_modules={}, blocked_modules={}, recursive_kernel_checked=False,
                   proof_acceptance=False, full_port_complete=False)
        result.write_text(json.dumps(row))
        with patch.object(r, 'EV', self.root), patch.object(r, 'delta_plan') as plan, \
                patch.object(r, 'source_successes', return_value=range(2062)) as successes:
            self.assertEqual(r.return_origin(self.stage), final)
            self.assertEqual([call.args[0] for call in plan.call_args_list],
                             [self.stage / name for name in r.RETURNS])
            self.assertEqual([call.args[1] for call in successes.call_args_list], r.RETURNS)
            for change in [dict(status='failed'), dict(blocked_modules={'B': ['A']}),
                           dict(full_port_complete=True), dict(recursive_kernel_checked=True)]:
                result.write_text(json.dumps(row | change))
                with self.assertRaisesRegex(ValueError, 'incomplete return'):
                    r.return_origin(self.stage)
            result.write_text(json.dumps(row))
            successes.return_value = range(2061)
            with self.assertRaisesRegex(ValueError, 'incomplete return'):
                r.return_origin(self.stage)

    def batch(self, start, item, *, extra=None, **changes):
        folder = self.root / r.DRIVER
        folder.mkdir(exist_ok=True)
        name = f'compiled-{start:04d}-{start:04d}'
        marker = dict(module=item, kind='compiled', receipt=str(r.BASE / r.DRIVER / 'evidence/receipt.json'),
                      full_port_complete=False, proof_acceptance=False)
        entries = [(f'compiled/{item}.json', json.dumps(marker).encode()), (item + '.vo', b'object')]
        if extra:
            entries.append((extra, b'bad'))
        paths, sha = self.archive([(r.DRIVER + '/' + p, b) for p,b in entries])
        archive = paths[0].rename(folder / (name + '.tar.gz'))
        row = dict(build=str(r.BASE / r.DRIVER), start=start, end=start, last=item,
                   file=archive.name, files=len(entries), sha256=sha, plan_sha256='plan',
                   recursive_kernel_checked=False, proof_acceptance=False, full_port_complete=False,
                   new_compiles=1, reused=0)
        (folder / (name + '.json')).write_text(json.dumps(row | changes))
        return archive

    def batches(self):
        with patch.object(r, 'EV', self.root), patch.object(r, 'driver_order', return_value=(['B','A','C'], 'plan')):
            return r.restore_batches(self.stage)

    def split_batch(self):
        from rocq_save_batch import publish
        p = self.batch(1, 'B')
        src = p.rename(self.root / p.name)
        return publish(src, p.parent, r.sha(src), limit=65)

    def test_cannot_replace_pinned_driver_index(self):
        folder = self.stage / r.DRIVER
        folder.mkdir()
        (folder / 'coqdep.json').write_bytes(b'{}')
        with self.assertRaisesRegex(ValueError, 'conflicting coqdep index'):
            r.driver_order(folder, expected=r.digest(b'{}'))

    def test_split_then_whole_batch(self):
        self.assertGreater(len(self.split_batch()), 2)
        self.batch(2, 'A')
        self.assertEqual(self.batches(), ['B','A'])

    def test_missing_middle_piece(self):
        parts = self.split_batch()
        parts[1].unlink()
        with self.assertRaisesRegex(ValueError, 'misnumbered'):
            self.batches()

    def test_short_final_piece(self):
        parts = self.split_batch()
        parts[-1].write_bytes(parts[-1].read_bytes()[:-1])
        with self.assertRaises(ValueError):
            self.batches()

    def test_wrong_piece_order(self):
        a,b = self.split_batch()[:2]
        first,second = a.read_bytes(),b.read_bytes()
        a.write_bytes(second)
        b.write_bytes(first)
        with self.assertRaises(ValueError):
            self.batches()

    def test_mixed_whole_and_slices(self):
        first = self.split_batch()[0]
        first.with_suffix('').write_bytes(b'bad')
        with self.assertRaisesRegex(ValueError, 'ambiguous'):
            self.batches()

    def test_orphan_piece(self):
        p = self.batch(1, 'B')
        (p.parent / 'compiled-0002-0002.tar.gz.part-000').write_bytes(b'bad')
        with self.assertRaisesRegex(ValueError, 'unpaired'):
            self.batches()

    def test_reject_bad_archive_digest(self):
        from rocq_save_batch import publish
        p = self.batch(1, 'B')
        with self.assertRaisesRegex(ValueError, 'reassembled'):
            publish(p, self.stage, '0'*64)

    def test_small_archive_keeps_name_and_rejects_overwrite(self):
        from rocq_save_batch import publish
        p = self.batch(1, 'B')
        self.assertEqual(publish(p, self.stage, r.sha(p), limit=p.stat().st_size),
                         [self.stage / p.name])
        with self.assertRaisesRegex(ValueError, 'already exists'):
            publish(p, self.stage, r.sha(p))

    def test_contiguous_prefix(self):
        self.batch(1, 'B')
        self.batch(2, 'A')
        self.assertEqual(self.batches(), ['B', 'A'])

    def test_batch_gap(self):
        self.batch(1, 'B')
        self.batch(3, 'C')
        with self.assertRaisesRegex(ValueError, 'discontinuous'):
            self.batches()

    def test_batch_without_manifest(self):
        self.batch(1, 'B').with_suffix('').with_suffix('.json').unlink()
        with self.assertRaisesRegex(ValueError, 'unpaired'):
            self.batches()

    def test_batch_extra_marker(self):
        self.batch(1, 'B', extra='compiled/A.json')
        with self.assertRaisesRegex(ValueError, 'wrong compiler markers'):
            self.batches()

    def test_batch_wrong_position(self):
        self.batch(1, 'A', last='B')
        with self.assertRaisesRegex(ValueError, 'wrong compiler markers'):
            self.batches()

    def test_batch_wrong_object(self):
        self.batch(1, 'B', extra='A.vo')
        with self.assertRaisesRegex(ValueError, 'wrong compiler markers'):
            self.batches()

    def test_batch_bad_counts(self):
        self.batch(1, 'B', new_compiles=0, reused=1)
        with self.assertRaisesRegex(ValueError, 'wrong compiler batch counts'):
            self.batches()

    def test_batch_bad_plan(self):
        self.batch(1, 'B', plan_sha256='other')
        with self.assertRaisesRegex(ValueError, 'metadata differs'):
            self.batches()

    def test_batch_different_bytes(self):
        self.batch(1, 'B').write_bytes(b'changed')
        with self.assertRaises(ValueError):
            self.batches()

    def test_batch_false_credit(self):
        self.batch(1, 'B', recursive_kernel_checked=True)
        with self.assertRaisesRegex(ValueError, 'invalid'):
            self.batches()

    def retry(self, *, suffix=('B',), build=None):
        parent, name = r.RETRIES
        if build:
            parent, name = r.DRIVER, build
        for d in (parent, name):
            (self.stage / d / 'compiled').mkdir(parents=True)
        marker = dict(module='A', kind='compiled', proof_acceptance=False, full_port_complete=False,
                      source_sha256='src', object_sha256='obj', dependencies={})
        original = dict(receipt=str(r.BASE / r.DRIVER / 'evidence/receipt.json'), receipt_sha256='first')
        parent_file = Path(parent, 'compiled/A.json')
        ref = original if parent == r.DRIVER else dict(original_compile_receipt=original,
                                                      kind='reused_successful_linux_compile')
        (self.stage / parent_file).write_text(json.dumps(marker | ref))
        origin = dict(path=str(r.BASE / parent_file), sha256=r.sha(self.stage / parent_file))
        child = marker | dict(kind='reused_successful_linux_compile', origin_marker=origin,
                              original_compile_receipt=original)
        folder = self.stage / name
        (folder / 'compiled/A.json').write_text(json.dumps(child))
        for mod in suffix:
            compiled = marker | dict(module=mod, receipt=str(r.BASE / name / 'evidence/receipt.json'))
            (folder / 'compiled' / (mod + '.json')).write_text(json.dumps(compiled))
            (folder / (mod + '.vo')).write_bytes(b'object')

        def verify():
            with patch.object(r, 'driver_order', return_value=(['A', 'B', 'C'], 'plan')):
                return r.retry_prefix(self.stage, name, parent, ['A'])
        return folder, verify

    def test_partial_retry(self):
        _, verify = self.retry()
        self.assertEqual(verify(), ['A', 'B'])

    def test_complete_retry(self):
        _, verify = self.retry(suffix=('B', 'C'))
        self.assertEqual(verify(), ['A', 'B', 'C'])

    def test_copy_only_retry(self):
        _, verify = self.retry(build=r.RETRIES[0], suffix=())
        self.assertEqual(verify(), ['A'])

    def test_copy_only_retry_cannot_compile(self):
        _, verify = self.retry(build=r.RETRIES[0])
        with self.assertRaisesRegex(ValueError, 'wrong new compiler outputs'):
            verify()

    def test_retry_gap(self):
        _, verify = self.retry(suffix=('C',))
        with self.assertRaisesRegex(ValueError, 'invalid compiler prefix'):
            verify()

    def test_retry_wrong_object_set(self):
        folder, verify = self.retry()
        (folder / 'B.vo').rename(folder / 'A.vo')
        with self.assertRaisesRegex(ValueError, 'wrong new compiler outputs'):
            verify()

    def test_retry_mismatched_parent_or_original_receipt(self):
        folder, verify = self.retry()
        path = folder / 'compiled/A.json'
        marker = json.loads(path.read_bytes())
        for change in (dict(origin_marker=marker['origin_marker'] | {'sha256': 'other'}),
                       dict(original_compile_receipt=marker['original_compile_receipt'] | {'receipt_sha256': 'other'}),
                       dict(dependencies={'Other': {}}), dict(source_sha256='other'), dict(object_sha256='other')):
            path.write_text(json.dumps(marker | change))
            with self.assertRaisesRegex(ValueError, 'different reused marker'):
                verify()

    def test_retry_claims_copied_object_as_new(self):
        folder, verify = self.retry()
        path = folder / 'compiled/A.json'
        marker = json.loads(path.read_bytes())
        marker.pop('original_compile_receipt')
        path.write_text(json.dumps(marker | dict(kind='compiled', receipt=str(r.BASE / folder.name / 'receipt.json'))))
        with self.assertRaisesRegex(ValueError, 'wrong compiler origin'):
            verify()

    def source_fixture(self):
        folder, _ = self.retry(build=r.SOURCES[0])
        result = dict(compiled_modules=['B'], reused_modules=['A'])
        (folder / 'result.json').write_text(json.dumps(result))
        parent = self.stage / r.DRIVER / 'identity.json'
        parent.write_text('{}')
        origins = [dict(path=str(r.BASE / r.DRIVER), identity_sha256=r.sha(parent))]
        (folder / 'identity.json').write_text(json.dumps(dict(origins=origins)))

        def verify():
            with patch.object(r, 'driver_order', return_value=(['B', 'A', 'C'], 'plan')):
                return r.source_successes(self.stage, folder.name)
        return folder, verify

    def test_source_interleaved_successes_skip_unfinished_module(self):
        _, verify = self.source_fixture()
        self.assertEqual(verify(), ['B', 'A'])

    def test_recorded_stop_only_at_next_module(self):
        folder, _ = self.source_fixture()
        cwd = r.BASE / folder.name
        path = Path('evidence/attempt/receipt.json')
        receipt = folder / path
        receipt.parent.mkdir(parents=True)
        stop = dict(status='resource_stopped', failure='RuntimeError: wall time cap',
                    command=['coqc', '-q', '-R', '.', 'ConLeche', 'E.v'], cwd=str(cwd),
                    expected_outputs=[str(cwd / 'E.vo')], proof_acceptance=False, full_port_complete=False)
        result = dict(compiled_modules=['B'], reused_modules=['A'], failed_modules={'C': {}},
                      blocked_modules={'D': ['C']}, status='failed', compile_only=True)

        def save(**edits):
            receipt.write_text(json.dumps(stop | edits))
            ref = dict(receipt=str(cwd / path), receipt_sha256=r.sha(receipt))
            (folder / 'result.json').write_text(json.dumps(result | dict(commands=[ref])))

        def recover(order):
            with patch.object(r, 'driver_order', return_value=(order, 'plan')):
                return r.source_successes(self.stage, folder.name)

        save()
        self.assertEqual(recover('ACDBEF'), ['A', 'B'])
        with self.assertRaisesRegex(ValueError, 'wrong source partition'):
            recover('ACDEBF')
        with self.assertRaisesRegex(ValueError, 'wrong compiler stop'):
            recover('ACDBFE')
        receipt.write_text('{}')
        with self.assertRaisesRegex(ValueError, 'changed stop receipt'):
            recover('ACDBEF')
        for change in [dict(status='command_failed'), dict(full_port_complete=True),
                       dict(outputs={'E.vo': 'unexpected'}), dict(failure='other')]:
            save(**change)
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, 'wrong compiler stop'):
                recover('ACDBEF')

    def test_worker_cannot_skip_memory_stop(self):
        folder, verify = self.source_fixture()
        result = folder / 'result.json'
        row = json.loads(result.read_bytes())
        with patch.object(r, 'DRAIN', folder.name):
            with self.assertRaisesRegex(ValueError, 'wrong worker stop partition'):
                verify()
            result.write_text(json.dumps(row | dict(failed_modules={}, blocked_modules={'C': []})))
            with self.assertRaisesRegex(ValueError, 'wrong worker stop partition'):
                verify()
            result.write_text(json.dumps(row | dict(failed_modules={}, blocked_modules={})))
            with self.assertRaisesRegex(ValueError, 'missing stop record'):
                verify()

    def test_worker_memory_stop(self):
        name = 'SourceParallelWorkerRegisteredHistory'
        folder = self.stage / r.DRAIN
        path = Path('evidence/attempt/receipt.json')
        local = folder / path
        local.parent.mkdir(parents=True)
        cwd = r.BASE / r.DRAIN
        limit = 12 * 1024**3
        policy = dict(timeout_seconds=300, rss_cap_bytes=limit)
        stop = dict(status='resource_stopped', exit_code=-15, policy=policy,
                    failure='RuntimeError: process-group RSS cap', sampled_peak_group_rss_bytes=limit+1,
                    command=['coqc', '-q', '-time', '-R', '.', 'ConLeche', name+'.v'], cwd=str(cwd),
                    expected_outputs=[str(cwd / (name+'.vo'))], proof_acceptance=False, full_port_complete=False)

        def verify(module=name, **edits):
            local.write_text(json.dumps(stop | edits))
            ref = dict(receipt=str(cwd / path), receipt_sha256=r.sha(local))
            result = dict(status='failed', compile_only=True, commands=[ref])
            return r.stopped_prefix(folder, ['OK', module, 'Later'], result, {'OK'})

        self.assertEqual(verify(), 1)
        for change in [dict(module='Elsewhere'), dict(status='command_failed'), dict(exit_code=0),
                       dict(failure='RuntimeError: wall time cap'), dict(sampled_peak_group_rss_bytes=limit),
                       dict(policy=policy | dict(rss_cap_bytes=limit-1)),
                       dict(policy=policy | dict(timeout_seconds=301)), dict(outputs={'unexpected.vo': 'a'})]:
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, 'wrong .*stop'):
                verify(**change)

    def test_worker_origin_coverage(self):
        base = self.root / 'main-stop-selected-v2/plan.json'
        base.parent.mkdir()
        base.write_bytes(b'base')
        names = [*r.TARGETS['main'], *r.MORE_MAIN]
        for name in names:
            folder = self.stage / name
            folder.mkdir()
            (folder / 'source-plan.json').write_text(json.dumps(dict(modules={'0': {}})))
        race = list(map(str, range(1747)))
        drain = list(map(str, range(8, 1762)))

        def markers(folder, m):
            return dict(source_sha256=m, object_sha256=m, dependencies={}, receipt=m, receipt_sha256=m)

        sources = {r.WORKERS[0]: race, r.DRAIN: drain}
        with patch.object(r, 'EV', self.root), patch.object(r, 'delta_plan') as plan, \
                patch.object(r, 'driver_marker', side_effect=markers) as marked, \
                patch.object(r, 'source_successes', side_effect=lambda stage, n: sources[n]):
            self.assertEqual(r.worker_origins(self.stage), sources)
            plan.assert_called_once_with(self.stage / r.DRAIN, b'base')
            sources[r.DRAIN] = drain[1:]
            with self.assertRaisesRegex(ValueError, 'worker coverage'):
                r.worker_origins(self.stage)
            sources[r.DRAIN] = drain[:-1] + ['0']
            with self.assertRaisesRegex(ValueError, 'worker coverage'):
                r.worker_origins(self.stage)
            sources[r.DRAIN] = drain
            marked.side_effect = lambda folder, m: markers(folder, m if folder.name != names[0] else 'new')
            with self.assertRaisesRegex(ValueError, 'different worker ancestor'):
                r.worker_origins(self.stage)
            (self.stage / names[0] / 'source-plan.json').write_text(json.dumps(dict(modules={'Other': {}})))
            with self.assertRaisesRegex(ValueError, 'missing worker ancestor'):
                r.worker_origins(self.stage)

    def test_operator_stop_bound_to_worker_and_log(self):
        folder, _ = self.source_fixture()
        cwd = r.BASE / folder.name
        path = Path('evidence/op/receipt.json')
        attempt = (folder / path).parent
        attempt.mkdir(parents=True)
        worker = dict(pid=33, pgrp=33, ppid=12, start_ticks=666)
        command = ['coqc', '-q', '-time', '-R', '.', 'ConLeche', 'E.v']
        request = dict(command=command, cwd=str(cwd), inputs={}, expected_outputs=[str(cwd / 'E.vo')])
        (attempt / 'request.json').write_text(json.dumps(request))
        (attempt / 'command.log').write_text('Chars 42\n')
        hashes = {p.name: r.sha(p) for p in attempt.iterdir()}
        run = request | dict(status='command_failed', exit_code=-15, elapsed_seconds=51,
            failure='RuntimeError: nonzero command exit', leader=worker, evidence_files=hashes,
            proof_acceptance=False, full_port_complete=False)
        observed = dict(signal='SIGTERM', action='operator stop in timed diagnostic',
            proof_acceptance=False, full_port_complete=False, elapsed=50, pid=33, identity=worker,
            request=str(cwd / path.with_name('request.json')), log_sha256=hashes['command.log'], last='Chars 42')
        stop = folder / 'timed-stop.json'
        stop.write_text(json.dumps(dict(result=dict(exit_code=0, output=json.dumps(observed)))))

        def recover(**edits):
            (folder / path).write_text(json.dumps(run | edits))
            ref = dict(receipt=str(cwd / path), receipt_sha256=r.sha(folder / path))
            result = dict(commands=[ref], status='failed', compile_only=True, failure='unexpected compiler failure')
            return r.stopped_prefix(folder, ['A', 'E'], result, {'A'})

        with self.assertRaisesRegex(ValueError, 'wrong compiler stop'):
            recover()
        with patch.object(r, 'EV', self.stage), patch.object(r, 'TIMED_STOPS', {folder.name: r.sha(stop)}):
            self.assertEqual(recover(), 1)
            for change in [dict(exit_code=1), dict(leader=worker | dict(start_ticks=667)),
                           dict(elapsed_seconds=1), dict(command=command[:-1]+['F.v'])]:
                with self.subTest(change=change), self.assertRaises(ValueError):
                    recover(**change)
            with (attempt / 'command.log').open('a') as log:
                log.write('extra')
            with self.assertRaisesRegex(ValueError, 'changed timed stop command.log'):
                recover()
            stop.write_text('{}')
            with self.assertRaisesRegex(ValueError, 'changed operator stop'):
                recover()

    def test_source_success_set(self):
        folder, verify = self.source_fixture()
        for new, reused in [(['B', 'C'], ['A']), (['B'], ['A','A']), ([], ['A']), (['B'], ['A', 'B'])]:
            (folder / 'result.json').write_text(json.dumps(dict(compiled_modules=new, reused_modules=reused)))
            with self.assertRaisesRegex(ValueError, 'wrong successful marker set'):
                verify()

    def test_source_failed_module_object_rejected(self):
        folder, verify = self.source_fixture()
        (folder / 'C.vo').write_bytes(b'stale')
        with self.assertRaisesRegex(ValueError, 'wrong new compiler outputs'):
            verify()

    def test_source_checks_immediate_marker(self):
        _, verify = self.source_fixture()
        parent = self.stage / r.DRIVER / 'compiled/A.json'
        parent.write_text(parent.read_text() + ' ')
        with self.assertRaisesRegex(ValueError, 'different reused marker'):
            verify()

    def test_source_checks_parent_identity(self):
        folder, verify = self.source_fixture()
        (self.stage / r.DRIVER / 'identity.json').write_text('changed')
        with self.assertRaisesRegex(ValueError, 'wrong source origin'):
            verify()
        (folder / 'identity.json').write_text('{"origins":[]}')
        with self.assertRaisesRegex(ValueError, 'unlisted marker origin'):
            verify()

    def test_source_keep_going_success_after_failure(self):
        folder, _ = self.source_fixture()
        result = dict(compiled_modules=['B'], reused_modules=['A'], failed_modules={'C': {}},
                      blocked_modules={'D': ['C']})
        with patch.object(r, 'driver_order', return_value=(['A', 'C', 'D', 'B'], 'plan')):
            (folder / 'result.json').write_text(json.dumps(result))
            self.assertEqual(r.source_successes(self.stage, folder.name), ['A', 'B'])
            result['blocked_modules'] = {'A': ['C']}
            (folder / 'result.json').write_text(json.dumps(result))
            with self.assertRaisesRegex(ValueError, 'wrong source partition'):
                r.source_successes(self.stage, folder.name)

    def test_source_legacy_writer_copy(self):
        writer = 'linux-push-writer-repair-v4'
        source = Path('linux-push-writer-v1/compiled/A.json')
        copied = Path(writer, 'copies/A.json')
        parent = Path(writer, 'compiled/A.json')
        def save(path, obj):
            file = self.stage / path
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_text(json.dumps(obj))
            return dict(path=str(r.BASE / path), sha256=r.sha(file))
        ref = dict(receipt='original', receipt_sha256='digest')
        compiled = dict(source_sha256='src', object_sha256='obj')
        original = save(source, compiled | ref)
        copy = save(copied, dict(destination=str(r.BASE / writer / 'A.vo'), destination_sha256='obj',
                    module_source_sha256='src', original_compile_marker=original, original_compile_receipt=ref))
        old = save(parent, compiled | dict(kind='reused_partial_certificate', copy_receipt=copy['path'],
                   copy_receipt_sha256=copy['sha256'], dependencies={'D':dict(object_sha256='dep', extra=True)}))
        child = compiled | dict(origin_marker=old, original_compile_receipt=ref,
                                dependencies={'D':dict(object_sha256='dep')})
        r.check_copy(self.stage, writer, 'A', child)
        (self.stage / source).write_text(json.dumps(compiled | ref) + ' ')
        with self.assertRaisesRegex(ValueError, 'different partial copy'):
            r.check_copy(self.stage, writer, 'A', child)

    def test_coqdep_order_is_bound_to_index_receipt_and_log(self):
        folder = self.stage / r.DRIVER
        folder.mkdir()
        original = r.BASE / r.DRIVER
        def save(file, obj):
            p = folder / file
            p.write_text(json.dumps(obj))
            return r.sha(p)
        plan = save('source-plan.json', dict(order=['A','B'], modules={'B':dict(imports=[]),'A':dict(imports=['B'])}))
        log = folder / 'command.log'
        log.write_bytes(b'B.v A.v\n')
        ref = save('receipt.json', dict(cwd=str(original), status='command_passed_not_proof_accepted',
                   command=['coqdep','-sort','-R','.','ConLeche','A.v','B.v'], exit_code=0,
                   inputs={str(original / 'source-plan.json'):plan}, evidence_files={'command.log':r.sha(log)}))
        index = save('coqdep.json', dict(order=['B','A'],receipt=str(original / 'receipt.json'),receipt_sha256=ref))
        with patch.object(r, 'COQDEP_SHA', index):
            self.assertEqual(r.driver_order(folder), (['B','A'], plan))
            log.write_bytes(b'A.v B.v\n')
            with self.assertRaisesRegex(ValueError, 'coqdep log differs'):
                r.driver_order(folder)
            (folder / 'receipt.json').write_text('{}')
            with self.assertRaisesRegex(ValueError, 'receipt.json'):
                r.driver_order(folder)
            (folder / 'coqdep.json').write_text('{}')
            with self.assertRaisesRegex(ValueError, 'coqdep index'):
                r.driver_order(folder)


if __name__ == '__main__':
    unittest.main()
