"""Offline evidence and isolated storage tests. No Git, proof or live build access."""
from contextlib import ExitStack
import fcntl
import os
from pathlib import Path
import stat
import tempfile
import unittest
from unittest.mock import patch

import rocq_first_miss_stopped as t
from rocq_diagnostic_archive import digest, encode, parse


class Evidence:
    stop: t.Stop

    @classmethod
    def setUpClass(cls):
        cls.case=t.verified(cls.stop,lambda p,h:t.archive.read_path(t.REPO/p,h))

    @classmethod
    def tearDownClass(cls):
        del cls.case

    def test_full_reconstruction(self):
        c=self.case
        self.assertEqual((len(c.objects),len(c.tree),len(c.plan['targets'])),(7721,15498,195))
        self.assertEqual({n:list(c.owners.values()).count(n) for n in t.ORIGINS},t.ORIGINS)
        self.assertEqual([c.owners[c.plan['order'][i]] for i in (0,7186,7226,7233)],list(t.ORIGINS))
        self.assertTrue(all(t.digest((t.REPO/t.EV.parent/(n+'.py')).read_bytes())==h
                            for n,h in t.TOOLS.items()))

    def test_owner_mutations(self):
        for key,replacement in [('build',self.stop.name+'0'),('assignment',[7185,41,7,488]),
                                ('origins',list(reversed(self.case.spec['origins'])))]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                t.selection(self.stop,dict(self.case.spec,**{key:replacement}),
                            (t.REPO/t.EV/self.stop.name/'delta.json').read_bytes(),None)

    def test_corrupt_frame(self):
        with self.assertRaises(ValueError):
            t.read_tree(self.stop,b'bad')

    def test_command_mutations(self):
        c=self.case
        meta,result=(parse(c.tree[k+'.json'].data) for k in ('identity','result'))
        first=c.plan['order'][0]+'.vo'
        for objs,root in [(dict(c.objects,**{first:'0'*64}),c.plan),
                          (c.objects,dict(c.plan,targets=list(reversed(c.plan['targets']))))]:
            with self.assertRaisesRegex(ValueError,'command or input map'):
                t.commands(self.stop,c.tree,c.spec,meta,result,root,objs,None,b'')

    def test_stop_mutations(self):
        result=parse(self.case.tree['result.json'].data)
        folder='evidence/'+self.stop.attempt+'/'
        files={n[len(folder):]:v.data for n,v in self.case.tree.items() if n.startswith(folder)}
        rc=parse(files['receipt.json'])
        review=(t.REPO/t.EV/self.stop.name/'inspect-stop.log').read_bytes()
        for r,s,f in [(dict(result,status='success'),rc,files),(result,dict(rc,exit_code=0),files),
                      (result,dict(rc,stop_action=[]),files),
                      (result,rc,dict(files,**{'command.log':b'CONTEXT SUMMARY'})),
                      (result,rc,dict(files,**{'samples.jsonl':files['samples.jsonl'].split(b'\n',1)[1]}))]:
            with self.assertRaises(ValueError):
                t.stopped(self.stop,r,s,f,rc['leader']['ppid'],review)

    def test_cannot_interchange_kernel_stops(self):
        result=parse(self.case.tree['result.json'].data)
        folder='evidence/'+self.stop.attempt+'/'
        files={n[len(folder):]:v.data for n,v in self.case.tree.items() if n.startswith(folder)}
        rc=parse(files['receipt.json'])
        review=(t.REPO/t.EV/self.stop.name/'inspect-stop.log').read_bytes()
        other=next(s for s in t.STOPS if s!=self.stop)
        with self.assertRaises(ValueError):
            t.stopped(other,result,rc,files,rc['leader']['ppid'],review)
        with self.assertRaises(ValueError):
            t.stopped(self.stop,result,rc,files,rc['leader']['ppid'],
                      (t.REPO/t.EV/other.name/'inspect-stop.log').read_bytes())


class EvidenceV1(Evidence, unittest.TestCase):
    stop=t.V1


class EvidenceV2(Evidence, unittest.TestCase):
    stop=t.V2


class Storage(unittest.TestCase):
    stop=t.V1

    def launch(self,name,argv):
        d=self.repo/t.EV/name
        d.mkdir(parents=True)
        start=encode(dict(kind='linux-driver-start',driver_pid=123,monitor_pid=234,argv=argv))
        end=encode(dict(kind='linux-driver-waitpid',driver_pid=123,monitor_pid=234,
                        launch_sha256=digest(start),wait_status=0,exit_code=0,signal=None))
        (d/'driver-start.json').write_bytes(start)
        (d/'driver-exit.json').write_bytes(end)
        return {'driver-start.json':digest(start),'driver-exit.json':digest(end)}

    def setUp(self):
        stack=ExitStack()
        self.addCleanup(stack.close)
        base=Path(stack.enter_context(tempfile.TemporaryDirectory())).resolve()
        self.native=base/'native'
        self.repo=base/'repo'
        self.lock=base/'proof.lock'
        self.lock.touch()
        (self.native/'recovery').mkdir(parents=True,mode=0o700)
        self.root=self.native/self.stop.name
        self.second=self.native/t.V2.name
        self.origin=self.native/next(iter(t.ORIGINS))
        stack.enter_context(patch.multiple(t,BASE=self.native,REPO=self.repo,DEFAULT_LOCK=self.lock))
        stack.enter_context(patch.multiple(t.guard,BASE=self.native,REPO=self.repo))
        stack.enter_context(patch.multiple(t.published,BASE=self.native,REPO=self.repo))
        stack.enter_context(patch.object(t.guard,'quiet'))
        stack.enter_context(patch.object(t.published,'git_bytes'))
        stack.enter_context(patch.object(t,'tool_checks',return_value='f'*64))
        (self.repo/t.INDEX.parent).mkdir(parents=True)
        origins,owners,objects,modules=[],{},{},{}
        for n in t.HOLD:
            (self.native/n/'compiled').mkdir(parents=True,mode=0o700)
            pins=self.launch(n,['dummy.py','--build',str(self.native/n)])
            for s in t.STOPS:
                if s.name==n:
                    stack.enter_context(patch.dict(s.pins,pins))
        toolchain=dict(runtime={},tool_sha256={},library_sha256={})
        for root in (self.root,self.second):
            (root/'identity.json').write_bytes(encode(toolchain))
        for i,n in enumerate(t.ORIGINS):
            name='M'+str(i)
            selected=self.native/n
            source=('(* source '+name+' *)').encode()
            data=b'copy '+name.encode()
            key=digest(data)
            vid='rocq/'+name+'.v'
            (self.repo/'rocq').mkdir(exist_ok=True)
            (self.repo/vid).write_bytes(source)
            modules[name]=dict(path=vid)
            owners[name]=n
            objects[name+'.vo']=key
            for p in (self.root,self.second,selected):
                (p/(name+'.v')).write_bytes(source)
                (p/(name+'.vo')).write_bytes(data)
                (p/(name+'.vo')).chmod(0o600)
                os.utime(p/(name+'.vo'),ns=(1577000000000000001+i,1578000000000000002+i))
            ref=dict(receipt='receipt.json',receipt_sha256='a'*64)
            shared=dict(module=name,source_sha256=digest(source),object_sha256=key,dependencies={},**t.FLAGS)
            original=encode(dict(**shared,kind='compiled',**ref))
            (selected/'compiled'/(name+'.json')).write_bytes(original)
            marker=dict(**shared,kind='reused_successful_linux_compile',origin_marker=dict(sha256=digest(original)),
                        original_compile_receipt=ref)
            for root in (self.root,self.second):
                (root/'compiled'/(name+'.json')).write_bytes(encode(marker))
            mode=i>0
            row=dict(name=n,profile='demo',compile_only=mode,driver_sha256='c'*64)
            identity=dict(**toolchain,profile='demo',compile_only=mode,driver_sha256='c'*64)
            outcome=dict(compile_only=mode,recursive_kernel_checked=not mode,failed_modules={},blocked_modules={},**t.FLAGS)
            for file,k,doc in [('identity.json','identity',identity),('result.json','result',outcome),
                               ('source-plan.json','plan_sha256',{}),('source-pins.json','source_pins_sha256',{})]:
                (selected/file).write_bytes(encode(doc))
                row[k]=digest(encode(doc))
            origins.append(row)
        self.cases={}
        for stop in t.STOPS:
            with t.directory(self.native/stop.name) as fd:
                tree,_=t.audit.snapshot_tree(fd)
            self.cases[stop.name]=t.Stopped(stop,tree,dict(origins=origins),owners.copy(),
                                             dict(modules=modules),objects.copy())
        stack.enter_context(patch.object(t,'verified',side_effect=lambda stop,read:self.cases[stop.name]))
        self.initial=self.state()
        plan=t.execute('plan')
        self.assertEqual(plan['protected_origins'],t.ORIGINS)
        self.assertEqual(plan['recursive_kernel_checked'],False)
        raw=encode(plan)+b'\n'
        self.sha=digest(raw)
        (self.repo/t.INDEX).write_bytes(raw)

    def state(self):
        rows={}
        for p in (root/name for root in (self.root,self.second)
                  for name in ['.',*(f'M{i}.vo' for i in range(4))]):
            if not p.exists():
                continue
            st=p.stat()
            rows[str(p.relative_to(self.native))]=(st.st_mtime_ns,st.st_atime_ns,stat.S_IMODE(st.st_mode),st.st_uid,st.st_gid,st.st_nlink)
        return rows

    def test_reversible_unchanged_origins(self):
        original=(self.origin/'M0.vo').stat()
        for action in ('verify','retire'):
            t.execute(action,self.sha)
            self.assertEqual(self.initial,self.state())
        self.assertEqual(t.execute('retire',self.sha,True)['changes'],8)
        self.assertEqual(t.execute('verify',self.sha)['initially_present'],0)
        self.assertEqual(t.execute('restore',self.sha)['changes'],8)
        self.assertEqual(t.execute('restore',self.sha,True)['changes'],8)
        self.assertEqual(self.initial,self.state())
        self.assertTrue(os.path.samestat(original,(self.origin/'M0.vo').stat()))
        self.assertFalse((self.origin/'M0.vo').samefile(self.root/'M0.vo'))
        self.assertEqual((self.root/'M0.vo').read_bytes(),b'copy M0')

        self.assertFalse((self.second/'M0.vo').samefile(self.root/'M0.vo'))
        self.assertEqual((self.second/'M0.vo').read_bytes(),b'copy M0')

    def test_wrong_index(self):
        with self.assertRaises(ValueError):
            t.execute('retire','f'*64,True)
        self.assertEqual(self.initial,self.state())

    def test_changed_origin_inputs(self):
        for leaf in ['identity.json','source-pins.json','source-plan.json','result.json',
                     'M0.v','M0.vo','compiled/M0.json']:
            with self.subTest(leaf=leaf):
                p=self.origin/leaf
                original,st=p.read_bytes(),p.stat()
                p.write_bytes(b'changed')
                with self.assertRaises(ValueError):
                    t.execute('retire',self.sha,True)
                self.assertEqual(self.initial,self.state())
                p.write_bytes(original)
                os.utime(p,ns=(st.st_atime_ns,st.st_mtime_ns))

    def test_changed_source_blocks_retire(self):
        (self.repo/'rocq/M0.v').write_bytes(b'different')
        with self.assertRaises(ValueError):
            t.execute('retire',self.sha,True)
        self.assertEqual(self.initial,self.state())

    def test_closed_new_consumer_or_new_source_allows_restore_only(self):
        t.execute('retire',self.sha,True)
        self.launch('later',['driver','--origin='+str(self.root)])
        (self.repo/'rocq/M0.v').write_bytes(b'changed')
        t.execute('restore',self.sha,True)
        with self.assertRaisesRegex(ValueError,'direct consumer'):
            t.execute('retire',self.sha,True)
        self.assertEqual(self.initial,self.state())

    def test_versions_are_components(self):
        self.launch('later',['reader','--origin='+str(self.root)+'0'])
        t.execute('retire',self.sha)

    def test_unfinished_launch_blocks_every_action(self):
        self.launch('later',['reader'])
        (self.repo/t.EV/'later/driver-exit.json').unlink()
        with self.assertRaises(FileNotFoundError):
            t.execute('retire',self.sha,True)
        self.assertEqual(self.initial,self.state())

    def test_changed_stopped_source(self):
        (self.root/'M2.v').write_bytes(b'changed')
        with self.assertRaises(ValueError):
            t.execute('retire',self.sha,True)
        self.assertEqual(self.initial,self.state())

    def test_unknown_and_linked(self):
        alias=self.root/'extraneous.vo'
        alias.symlink_to(self.origin/'M0.vo')
        with self.assertRaises(ValueError):
            t.execute('retire',self.sha,True)
        alias.unlink()
        os.link(self.origin/'M0.vo',alias)
        with self.assertRaises(ValueError):
            t.execute('retire',self.sha,True)
        self.assertTrue((self.root/'M0.vo').exists())

    def test_proof_lock(self):
        with self.lock.open('rb') as lock:
            fcntl.flock(lock,fcntl.LOCK_EX)
            with self.assertRaises(BlockingIOError):
                t.execute('retire',self.sha,True)
        self.assertEqual(self.initial,self.state())

    def test_probe_failure_before_mutation(self):
        with patch.object(t.guard,'probe_link',side_effect=OSError('probe failure')):
            with self.assertRaises(OSError):
                t.execute('retire',self.sha,True)
        self.assertEqual(self.initial,self.state())

    def test_interruption_requires_restore(self):
        old=os.unlink
        def interrupted(leaf,**kwargs):
            if leaf=='M1.vo':
                raise OSError('interrupted')
            return old(leaf,**kwargs)
        with patch.object(os,'unlink',side_effect=interrupted):
            with self.assertRaises(OSError):
                t.execute('retire',self.sha,True)
        self.assertFalse((self.root/'M0.vo').exists())
        with self.assertRaises(ValueError):
            t.execute('retire',self.sha,True)
        self.assertEqual(t.execute('restore',self.sha,True)['changes'],1)
        self.assertEqual(self.initial,self.state())

    def test_restore_requires_retained_origin(self):
        t.execute('retire',self.sha,True)
        (self.origin/'M0.vo').unlink()
        with self.assertRaises(FileNotFoundError):
            t.execute('restore',self.sha,True)
        self.assertEqual(len(self.state()),2)

    def test_restore_mixed_forbidden_alias(self):
        t.execute('retire',self.sha,True)
        (self.root/'M0.vo').symlink_to(self.origin/'M0.vo')
        with self.assertRaises(ValueError):
            t.execute('restore',self.sha,True)
        self.assertTrue((self.root/'M0.vo').is_symlink())

    def test_mode_mutation(self):
        (self.root/'M1.vo').chmod(0o644)
        with self.assertRaises(ValueError):
            t.execute('retire',self.sha,True)
        self.assertEqual(len(self.state()),10)

    def test_wrong_index_rehashed(self):
        plan=parse((self.repo/t.INDEX).read_bytes())
        plan['protected_origins'][self.stop.name]=1
        bad=encode(plan)+b'\n'
        (self.repo/t.INDEX).write_bytes(bad)
        with self.assertRaisesRegex(ValueError,'different committed storage plan'):
            t.execute('retire',digest(bad),True)
        self.assertEqual(self.initial,self.state())

    def test_busy_copy_lock(self):
        with (self.root/'M0.vo').open('rb') as obj:
            fcntl.flock(obj,fcntl.LOCK_EX)
            with self.assertRaises(BlockingIOError):
                t.execute('retire',self.sha,True)
        self.assertEqual(self.initial,self.state())

    def test_native_lock(self):
        with t.directory(self.native) as fd:
            fcntl.flock(fd,fcntl.LOCK_EX)
            with self.assertRaises(BlockingIOError):
                t.execute('retire',self.sha,True)
        self.assertEqual(self.initial,self.state())

    def test_no_clobber(self):
        t.execute('retire',self.sha,True)
        (self.root/'M0.vo').write_bytes(b'unknown')
        with self.assertRaises(ValueError):
            t.execute('restore',self.sha,True)
        self.assertEqual((self.root/'M0.vo').read_bytes(),b'unknown')

    def test_changed_second_trial_prevents_any_retirement(self):
        (self.second/'M3.vo').write_bytes(b'wrong')
        with patch.object(t.guard,'probe_link') as probe, self.assertRaises(ValueError):
            t.execute('retire',self.sha,True)
        probe.assert_not_called()
        self.assertTrue((self.root/'M0.vo').exists())

    def test_bad_second_origin_prevents_any_retirement(self):
        origin=list(t.ORIGINS)[-1]
        (self.native/origin/'M3.vo').write_bytes(b'changed')
        with self.assertRaises(ValueError):
            t.execute('retire',self.sha,True)
        self.assertEqual(self.initial,self.state())

    def test_swapped_case_prevents_any_retirement(self):
        self.cases[t.V2.name]=self.cases[t.V1.name]
        with self.assertRaisesRegex(ValueError,'swapped audit'):
            t.execute('retire',self.sha,True)
        self.assertEqual(self.initial,self.state())

    def test_second_launch_blocks_retire(self):
        self.launch('later',['driver','--origin='+str(self.second)])
        with self.assertRaisesRegex(ValueError,'direct consumer'):
            t.execute('retire',self.sha,True)
        self.assertEqual(self.initial,self.state())

    def test_interruption_between_trials(self):
        update=t.update
        def interrupted(case,*args):
            if case.stop==t.V2:
                raise OSError('interrupted')
            update(case,*args)
        with patch.object(t,'update',side_effect=interrupted), self.assertRaises(OSError):
            t.execute('retire',self.sha,True)
        self.assertFalse((self.root/'M0.vo').exists())
        self.assertTrue((self.second/'M0.vo').exists())
        with self.assertRaisesRegex(ValueError,'partially retired pair'):
            t.execute('retire',self.sha,True)
        self.assertEqual(t.execute('restore',self.sha,True)['changes'],4)
        self.assertEqual(self.initial,self.state())

    def test_bad_second_copy_blocks_repair_of_first(self):
        t.execute('retire',self.sha,True)
        (self.second/'M0.vo').write_bytes(b'unknown')
        with self.assertRaises(ValueError):
            t.execute('restore',self.sha,True)
        self.assertFalse((self.root/'M0.vo').exists())
        self.assertEqual((self.second/'M0.vo').read_bytes(),b'unknown')


if __name__=='__main__':
    unittest.main()
