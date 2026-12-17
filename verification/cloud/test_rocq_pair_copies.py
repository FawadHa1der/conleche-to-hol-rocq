"""Static publication checks and isolated fixture tests. No live builds or Git."""
from contextlib import ExitStack
import fcntl
import os
import re
from types import SimpleNamespace
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import rocq_pair_copies as e
import rocq_worker_guard_copies as g
import rocq_superseded_copies as earlier
from test_rocq_staged_sources import checked_tree
from rocq_diagnostic_archive import digest, encode, parse, need


V1,V2,V3,V4,V5,V6 = e.TARGETS
CURRENT = e.CURRENT


class Objects(unittest.TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        self.root = Path(stack.enter_context(TemporaryDirectory())).resolve()
        lock = self.root/'lock'
        lock.touch()
        stack.enter_context(patch.multiple(g,BASE=self.root,DEFAULT_LOCK=lock))
        stack.enter_context(patch.object(e.copies.origins,'BASE',self.root))
        stack.enter_context(patch.object(earlier,'BASE',self.root))
        self.audit = self.root/g.AUDIT
        self.audit.mkdir()
        self.audited = {}
        for m in ('Reuse','Another','Fresh'):
            obj,src = m.encode(),(m+' source').encode()
            self.audited[m+'.vo'] = (digest(obj),digest(src))
            (self.audit/(m+'.vo')).write_bytes(obj)
            (self.audit/(m+'.v')).write_bytes(src)
        self.public = {g.BASE_ARCHIVE:b'fixture'}
        self.trees = {}
        for n in (*e.TARGETS,CURRENT):
            root = self.root/n
            tree = self.trees[n] = checked_tree(root)
            g.retry.reconstruct(self.root,n,tree)
            for m in ('Reuse','Another','Fresh'):
                (root/(m+'.vo')).write_bytes(m.encode())
            stamp = tree[''].mtime
            os.utime(root,ns=(stamp,stamp))

        checkpath = g.EVIDENCE/CURRENT/'check-origins.log'
        self.public[checkpath] = encode({'ok':True})
        self.manifest = dict(current=CURRENT,pins={CURRENT:{'check-origins.log':digest(self.public[checkpath])}})
        self.origins = SimpleNamespace(hashes={})
        stack.enter_context(patch.object(e.joint,'TOOLCHAIN',()))
        stack.enter_context(patch.object(e.joint,'shared_plan',return_value=b'shared'))
        stack.enter_context(patch.object(e.joint.inc,'Origins',return_value=self.origins))
        stack.enter_context(patch.object(e.joint.inc,'inspect_origins',return_value={'ok':True}))
        stack.enter_context(patch.object(e,'predecessor',return_value={}))
        stack.enter_context(patch.object(e,'lineage'))
        stack.enter_context(patch.object(e,'MANIFEST_SHA','4'*64))
        expected = digest(encode({'Another.vo':digest(b'Another')}))
        stack.enter_context(patch.object(e,'SELECTIONS',dict.fromkeys(e.TARGETS,(1,expected))))
        def committed(path,key):
            data = self.public[path]
            need(key == digest(data), 'uncommitted')
            return data
        stack.enter_context(patch.object(g,'committed',side_effect=committed))
        stack.enter_context(patch.object(g.retry,'V4',digest(b'fixture')))
        stack.enter_context(patch.object(g.retry,'read_base',return_value=('base',{})))
        stack.enter_context(patch.object(e,'record',side_effect=lambda n,*args:
            (self.trees[n],parse(self.trees[n]['result.json'].data))))
        stack.enter_context(patch.object(e,'review',return_value=self.manifest))
        stack.enter_context(patch.object(g,'recovery',return_value=self.audited))
        self.before = self.snapshot()
        self.plan = e.execute('plan')
        data = self.public[e.PLAN] = encode(self.plan)+b'\n'
        self.sha = digest(data)

    def snapshot(self):
        return {n:g.retry.scan(self.root/n,objects=True) for n in (*e.TARGETS,CURRENT)}

    def apply(self,action='retire',only=None):
        return e.execute(action,self.sha,True,only)

    def test_dry_run_and_roundtrip(self):
        dry = e.execute('retire',self.sha)
        self.assertFalse(dry['applied'] or dry['proof_acceptance'] or dry['full_port_complete'])
        self.assertEqual(dry['changes'],dict.fromkeys(e.TARGETS,1))
        self.assertEqual(self.before,self.snapshot())
        self.assertEqual(self.apply()['changes'],dry['changes'])
        self.assertEqual(e.execute('retire',self.sha)['bytes'],0)
        sparse = self.snapshot()
        self.assertEqual(sparse[CURRENT],self.before[CURRENT])
        for n in e.TARGETS:
            self.assertEqual(sparse[n][0],self.before[n][0])
            self.assertEqual(sparse[n][1].keys(),{'Fresh.vo','Reuse.vo'})
        self.apply('restore')
        self.assertEqual(self.before,self.snapshot())
        self.assertEqual(e.execute('plan'),self.plan)
        self.assertFalse((self.root/V1/'Another.vo').samefile(self.audit/'Another.vo'))

    def test_recovery_requires_no_other_working_copy(self):
        self.apply()
        for n in (*e.TARGETS,CURRENT):
            if n != V2:
                (self.root/n).rename(self.root/('inactive-'+n))
        self.apply('restore',V2)
        self.assertEqual(g.retry.scan(self.root/V2,objects=True),self.before[V2])

    def test_reject_changed_origin_and_fresh_input(self):
        (self.root/CURRENT/'Another.vo').write_bytes(b'other')
        with self.assertRaisesRegex(ValueError,'altered compiler'):
            self.apply()
        (self.root/CURRENT/'Another.vo').write_bytes(b'Another')
        for k in ('Fresh.vo','Reuse.vo'):
            path = self.root/V4/k
            data = path.read_bytes()
            path.write_bytes(b'changed')
            with self.assertRaisesRegex(ValueError,'altered compiler'):
                self.apply()
            path.write_bytes(data)
        self.assertTrue((self.root/V1/'Another.vo').exists())

    def test_reject_changed_audit(self):
        (self.audit/'Another.v').write_bytes(b'changed')
        with self.assertRaisesRegex(ValueError,'source differs'):
            self.apply()
        (self.audit/'Another.v').write_bytes(b'Another source')
        (self.audit/'Another.vo').write_bytes(b'changed')
        with self.assertRaisesRegex(ValueError,'object differs'):
            self.apply()
        self.assertEqual(self.before,self.snapshot())

    def test_reject_wrong_scope_and_plan(self):
        for n in (e.eq.ENTRY,CURRENT,'../other',*g.PROTECTED,*g.SERIES):
            with self.assertRaises(ValueError):
                self.apply(only=n)
        with self.assertRaises(ValueError):
            e.execute('retire','0'*64,True)
        self.assertEqual(self.before,self.snapshot())

    def test_locks_and_restore_probe(self):
        with g.DEFAULT_LOCK.open('rb') as fd:
            fcntl.flock(fd,fcntl.LOCK_EX)
            with self.assertRaises(BlockingIOError):
                self.apply()
        with g.directory(self.root) as fd:
            fcntl.flock(fd,fcntl.LOCK_EX)
            with self.assertRaises(BlockingIOError):
                self.apply()
        with patch.object(g,'roundtrip',side_effect=OSError),self.assertRaises(OSError):
            self.apply()
        self.assertEqual(self.before,self.snapshot())

    def test_interruption_and_alias(self):
        leaf = self.root/V4/'Another.vo'
        leaf.unlink()
        self.apply('restore',V4)
        self.assertEqual(self.before,self.snapshot())
        os.link(leaf,self.root/'alias')
        with self.assertRaises(ValueError):
            self.apply()


    def test_reject_viewed_file_used_by_original_compiler(self):
        self.origins.hashes[self.root/V3/'Another.vo'] = digest(b'Another')
        with self.assertRaisesRegex(ValueError,'live compiler input'):
            self.apply()
        self.assertEqual(self.before,self.snapshot())

    def test_reject_origin_recheck_and_wrong_selection(self):
        with patch.object(e.joint.inc,'inspect_origins',return_value={'ok':False}):
            with self.assertRaisesRegex(ValueError,'changed successor'):
                self.apply()
        with patch.dict(e.SELECTIONS,{V4:(1,'a'*64)}):
            with self.assertRaisesRegex(ValueError,'reviewed selection'):
                self.apply()
        self.assertEqual(self.before,self.snapshot())

    def test_metadata_and_modes(self):
        path = self.root/V1/'Another.vo'
        old = path.stat()
        path.chmod(0o600 if old.st_mode & 0o077 else 0o640)
        with self.assertRaisesRegex(ValueError,'metadata'):
            self.apply()
        path.chmod(old.st_mode & 0o777)
        os.utime(path,ns=(old.st_atime_ns,old.st_mtime_ns+1))
        with self.assertRaisesRegex(ValueError,'metadata'):
            self.apply()
        os.utime(path,ns=(old.st_atime_ns,old.st_mtime_ns))
        self.apply(only=V1)
        self.apply('restore',V1)
        new = path.stat()
        for k in ('st_uid','st_gid','st_mode','st_mtime_ns','st_size'):
            self.assertEqual(getattr(old,k),getattr(new,k))
        self.assertEqual(self.before,self.snapshot())

    def test_protect_original_objects_and_committed_plan(self):
        # The command consumes Reuse.vo and produces Fresh.vo. The audit
        # also has both of those, but neither can be made sparse.
        self.assertEqual(set(self.plan['copies'][V1]),{'Another.vo'})
        self.public[e.PLAN] += b' '
        with self.assertRaisesRegex(ValueError,'uncommitted'):
            self.apply()
        self.assertEqual(self.before,self.snapshot())


class Rules(unittest.TestCase):
    def test_wrong_target_and_current(self):
        with patch.object(g,'committed',side_effect=AssertionError('unexpected I/O')):
            for n in [CURRENT,g.AUDIT,e.eq.EQ3,CURRENT+'/x',e.PREFIX+'05',e.PREFIX+'8']:
                with self.assertRaises(ValueError):
                    e.execute('retire','0'*64,True,n)

    def test_lineage(self):
        def item(value):
            return SimpleNamespace(data=encode(value))
        toolchain = dict.fromkeys(e.joint.TOOLCHAIN,'same')
        ref = dict(receipt='actual',receipt_sha256='f'*64)
        fields = dict(source_sha256='s',object_sha256='o',dependencies={})
        key = 'compiled/Import.json'
        previous = {'identity.json':item(toolchain),key:item(dict(**ref,**fields)),
                    'result.json':item(dict(compiled_modules=['Import'],reused_modules=[]))}
        marker = dict(path=str(g.BASE/V1/key),sha256=digest(previous[key].data))
        origins = [dict(path=str(g.BASE/V1),identity_sha256=digest(previous['identity.json'].data))]
        def run(row):
            tree = {'identity.json':item(dict(toolchain,origins=origins)),key:item(row)}
            e.lineage(V2,tree,dict(reused_modules=['Import']),V1,previous)
        row = dict(**fields,origin_marker=marker,original_compile_receipt=ref)
        run(row)
        for patching in [dict(object_sha256='x'),dict(source_sha256='x'),dict(dependencies={'x':{}}),
                          dict(original_compile_receipt=dict(ref,receipt='other')),
                          dict(origin_marker=dict(marker,path='other')),
                          dict(origin_marker=dict(marker,sha256='0'*64))]:
            with self.assertRaisesRegex(ValueError,'copied marker'):
                run(dict(row,**patching))
        absent = item(dict(compiled_modules=['Import'],reused_modules=['Other']))
        with patch.dict(previous,{'result.json':absent}),self.assertRaisesRegex(ValueError,'successes'):
            run(row)
        origins[0]['identity_sha256'] = '0'*64
        with self.assertRaisesRegex(ValueError,'wrong parent'):
            run(row)

class Published(unittest.TestCase):
    """Only fixed, small published metadata from v1–7 and historical checks."""

    def test_history_and_selections(self):
        base = Path(g.__file__).resolve().parents[2]
        shared = e.joint.shared_plan()
        def read(path,key):
            file = Path(e.__file__).with_name('manifest.json') if path == e.MANIFEST else None
            raw = (file if file and file.exists() else base/path).read_bytes()
            need(digest(raw) == key,'changed publication')
            return raw
        audited = parse(read(g.EVIDENCE/g.AUDIT/'kernel-receipt.json',
                             g.AUDIT_PINS['kernel-receipt.json']))['inputs']
        doc = dict(schema=4,audit=g.AUDIT,current=CURRENT,pins={},superseded={},
                   eq_sha256=e.EQ_SHA,**g.FLAGS)
        read(g.EVIDENCE.parent/'rocq_worker_eq_copies.py',e.EQ_SHA)
        parent = e.eq.EQ3
        prior = parse(e.unpack(shared,parse((base/g.EVIDENCE/parent/'delta.json').read_bytes()))[0])['modules']
        for n in e.SERIES:
            rel = g.EVIDENCE/n
            source = base/rel
            pins = doc['pins'][n] = {k:digest((source/k).read_bytes()) for k in e.sidecars(n)}
            info = parse((source/'archive.json').read_bytes())
            if n in e.TARGETS:
                doc['superseded'][n] = info['archive_sha256']
            plan,sources = e.unpack(shared,parse((source/'delta.json').read_bytes()))
            modules = parse(plan)['modules']
            logs = (source/'driver.log').read_text()
            calls = re.findall(r'^(\d+)/'+str(info['modules'])+r' (\w+): (compiled|failed|reused_successful_linux_compile|blocked by)',logs,re.M)
            self.assertEqual([int(i) for i,m,status in calls],list(range(1,len(modules)+1)))
            self.assertEqual({m for i,m,status in calls},set(modules))
            protected = {dep for i,m,status in calls if status in ('compiled','failed')
                         for dep in modules[m]['imports']}
            reused = {m for i,m,status in calls if status == 'reused_successful_linux_compile'}
            self.assertEqual(len(reused),info['reused'])
            donor = g.BASE/g.AUDIT
            selected = {m+'.vo':audited[str(donor/(m+'.vo'))] for m in reused-protected
                        if audited.get(str(donor/(m+'.v'))) == modules[m]['sha256']}
            if n in e.TARGETS:
                self.assertEqual((len(selected),digest(encode(selected))),e.SELECTIONS[n])
            self.assertEqual(prior,{m:modules[m] for m in reused})
            compiled = [m for i,m,status in calls if status == 'compiled']
            prior = {m:modules[m] for m in (*reused,*compiled)}
            driver = parse((source/'driver-start.json').read_bytes())
            identity = dict(profile='agua',driver_sha256=driver['driver_sha256'],
                            keep_going=True,compiler_timing=True,origins=[{'path':str(g.BASE/parent)}])
            if '--short-trials' in driver['argv']:
                identity['trial_seconds'] = 45
            tree = {k:SimpleNamespace(data=v) for k,v in {
                'source-plan.json':plan,'source-pins.json':sources,'identity.json':encode(identity)}.items()}
            failed = dict(status='failed',compile_only=True,recursive_kernel_checked=False,
                          partial_certificate_issued=False,**g.FLAGS,reused_modules=sorted(reused),
                          compiled_modules=compiled,failed_modules={m:{} for i,m,s in calls if s=='failed'},
                          blocked_modules={m:[] for i,m,s in calls if s=='blocked by'},
                          failure=logs.splitlines()[-1].removeprefix('RuntimeError: '))
            with patch.object(g,'committed',side_effect=read),patch.object(g,'archived',return_value=(tree,failed)):
                self.assertEqual(e.record(n,doc,{},shared),(tree,failed))
            parent = n
        self.assertEqual(digest(encode(doc)+b'\n'),e.MANIFEST_SHA)
        with patch.object(g,'committed',side_effect=read):
            self.assertEqual(e.review(),doc)
        with patch.object(g,'PROTECTED',{V1}), self.assertRaises(ValueError):
            e.validate_manifest(doc)
        with self.assertRaisesRegex(ValueError,'protected build'):
            e.validate_manifest(dict(doc,current=V6))
        del doc['pins'][V1]['delta.json']
        with self.assertRaisesRegex(ValueError,'unreviewed publication'):
            e.validate_manifest(doc)

        # The retained trial is a specific failed diagnostic with a verified
        # subset of 1,691 imports. It gives no credit for either report.
        for patching in [dict(status='compiled_diagnostic_not_kernel_checked'),
                         dict(failed_modules={'X':{}}),dict(blocked_modules={}),dict(failure='other'),
                         dict(reused_modules=failed['reused_modules'][:-1]),dict(compile_only=False),
                         dict(recursive_kernel_checked=True),dict(proof_acceptance=True)]:
            with self.assertRaises(ValueError):
                e.validate_trial(CURRENT,tree,dict(failed,**patching))
        copied = parse(plan)
        copied['modules'][failed['reused_modules'][0]]['sha256'] = 'different'
        tree['source-plan.json'].data = encode(copied)
        with self.assertRaisesRegex(ValueError,'retained v7'):
            e.validate_trial(CURRENT,tree,failed)
        copied['modules'][e.ROOTS[-1]]['sha256'] = 'different'
        tree['source-plan.json'].data = encode(copied)
        with self.assertRaisesRegex(ValueError,'scope or reports'):
            e.validate_trial(CURRENT,tree,failed)


if __name__ == '__main__':
    unittest.main()
