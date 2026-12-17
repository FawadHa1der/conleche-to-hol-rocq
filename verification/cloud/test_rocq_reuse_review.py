"""Synthetic files only. Mock Git with immutable bytes; no proof jobs or actual Git access."""
from contextlib import ExitStack
import errno
import fcntl
import gzip
import io
import os
from pathlib import Path
import stat
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import rocq_reuse_review as tool
from rocq_reuse_review import archive, digest, encode, parse, staged, copies, published
from test_rocq_staged_sources import checked_tree
from test_rocq_extra_copies import archive as tar_bytes


def metadata(path):
    s=path.stat()
    return stat.S_IMODE(s.st_mode),s.st_mtime_ns,s.st_atime_ns,s.st_size


class Fiction:
    generation=1

    def setUp(self):
        ctx=ExitStack()
        self.addCleanup(ctx.close)
        self.ctx=ctx
        self.temp=Path(ctx.enter_context(tempfile.TemporaryDirectory())).resolve()
        self.repo=self.temp/'checkout'
        self.base=self.temp/'native'
        self.base.mkdir()
        (self.base/'recovery').mkdir(mode=0o700)
        ctx.enter_context(patch.object(tool,'HISTORICAL',{self.generation:frozenset()}))
        self.repo.mkdir()
        self.lock=self.temp/'proof.lock'
        self.lock.touch()
        self.publications={}
        self.a='agua-demo-inactive-v1'
        self.b='agua-demo-inactive-v2'
        self.names=[self.a,self.b]
        ctx.enter_context(patch.multiple(tool,BASE=self.base,REPO=self.repo,DEFAULT_LOCK=self.lock))
        ctx.enter_context(patch.multiple(staged,BASE=self.base))
        ctx.enter_context(patch.multiple(published,REPO=self.repo,BASE=self.base))
        ctx.enter_context(patch.object(copies.origins,'EV',self.repo/tool.EVIDENCE))
        ctx.enter_context(patch.object(copies,'MANIFESTS',self.repo/tool.EVIDENCE.parent/'retry-manifests'))
        ctx.enter_context(patch.object(published,'git_bytes',self.git_bytes))
        ctx.enter_context(patch.object(tool,'quiet'))
        ctx.enter_context(patch.object(tool,'tool_checks',return_value='0'*64))
        buf=io.BytesIO()
        with tarfile.open(mode='w',fileobj=buf) as tar:
            root=tarfile.TarInfo('base')
            root.type=tarfile.DIRTYPE
            tar.addfile(root)
        base=gzip.compress(buf.getvalue())
        ctx.enter_context(patch.object(archive,'V4',self.publish(staged.BASE_ARCHIVE,base)))
        base=archive.read_base(base)[1]
        self.trees,self.archives,self.trials,self.originals,self.inputs={},{},{},{},{}
        self.specs={}
        self.objects={}
        self.folder=tool.EVIDENCE/f'rocq-staged-sources-v{self.generation}'
        for name in self.names:
            root=self.base/name
            t=self.trees[name]=checked_tree(root)
            archive.reconstruct(self.base,name,t)
            source=staged.sources(name,t)
            trial=dict(count=len(source),bytes=sum(r[-1] for r in source.values()),
                       selection_sha256=digest(encode(source)))
            if self.generation==4:
                packed=tar_bytes(name,t)
                basename='build.tar.gz'
                rough=archive.read_base(packed)[1]
                self.specs[name]=dict(times=copies.history_times(rough,t,'plan'),failed=True)
                trial['source_times']={p:r[2] for p,r in source.items()}
            else:
                basename='build.retry.xz'
                packed=archive.pack_bytes(base,archive.V4,name,t)
            self.trials[name]=trial
            self.archives[name]=self.publish(tool.EVIDENCE/name/basename,packed)
            self.publish(tool.EVIDENCE/name/'archive.json',encode(dict(
                build=name,base_sha256=archive.V4,archive_sha256=self.archives[name],**tool.FLAGS)))
            for leaf in source:
                (root/leaf).unlink()
            for n in ['Fresh','Reuse']:
                (root/(n+'.vo')).write_bytes(n.encode())
            os.utime(root,ns=(t[''].mtime,t[''].mtime))
            self.objects[name]={'Another.vo':digest(b'Another')}
            self.originals[name]={p:metadata(root/p) for p in (
                '', 'compiled','compiled/Reuse.json','compiled/Another.json',*tool.SUMMARY)}
            self.inputs[name]={p:(root/p).read_bytes() for p in (
                'Reuse.vo','Fresh.vo','compiled/Fresh.json','Fresh.v','controls/linux_job.py',
                'evidence/attempt5/receipt.json','evidence/attempt6/command.log')}
        manifest=self.publish(tool.EVIDENCE.parent/'retry-manifests'/(digest(encode(self.archives))+'.json'),
                              encode(self.archives))
        ctx.enter_context(patch.object(staged,'MANIFESTS',(manifest,)))
        if self.generation==4:
            ctx.enter_context(patch.object(staged,'recent',return_value=(
                self.folder/'plan.json',self.archives,self.specs)))
        plan=dict(schema=self.generation,base=None if self.generation==4 else archive.V4,
                  archives=self.archives,trials=self.trials,**tool.FLAGS)
        k=self.publish(self.folder/'plan.json',encode(plan)+b'\n')
        def prior(applied):
            return self.publish(self.folder/('retired.json' if applied else 'checked.json'),
                encode(dict(action='retire',applied=applied,only=None,root_mtime_repairs=[],
                bytes=sum(t['bytes'] for t in self.trials.values()) if applied else 0,
                changes={n:t['count'] if applied else 0 for n,t in self.trials.items()},
                plan_sha256=k,**tool.FLAGS)))
        pins=tool.Pins(2,k,prior(True),prior(False),tool.EMPTY,tool.EMPTY)
        ctx.enter_context(patch.object(tool,'PINS',{self.generation:pins}))
        ctx.enter_context(patch.object(tool,'object_indexes',return_value=self.objects))
        self.plan=tool.execute('plan',self.generation)
        self.pin=self.publish(tool.plan_path(self.generation),encode(self.plan)+b'\n')
        self.first=self.base/self.a/'compiled/Reuse.json'

    def publish(self,rel,data):
        p=self.repo/rel
        p.parent.mkdir(parents=True,exist_ok=True)
        p.write_bytes(data)
        self.publications[rel]=data
        return digest(data)

    def git_bytes(self,repo,rel,expected):
        tool.need(repo==self.repo and rel in self.publications and
                  digest(self.publications[rel])==expected,'Git publication mismatch')

    def action(self,action='retire',only=None,apply=True):
        return tool.execute(action,self.generation,self.pin,apply,only)


class Scenarios:
    def test_roundtrip(self):
        dry=self.action(apply=False)
        self.assertEqual(dry['count'],10)
        self.assertTrue(self.first.is_file())
        self.assertFalse(dry['proof_acceptance'] or dry['full_port_complete'])
        applied=self.action()
        self.assertEqual(applied['changes'],dry['changes'])
        self.assertEqual(self.action(apply=False)['count'],0)
        for n in self.names:
            for p in self.originals[n]:
                if p not in ('','compiled'):
                    self.assertFalse((self.base/n/p).exists())
            for p,data in self.inputs[n].items():
                self.assertEqual((self.base/n/p).read_bytes(),data)
        self.assertEqual(self.action('restore',apply=False)['count'],10)
        self.assertEqual(self.action('restore')['count'],10)
        for n in self.names:
            for p,attrs in self.originals[n].items():
                path=self.base/n/p
                self.assertEqual(metadata(path),attrs,p)
                if p not in ('','compiled'):
                    self.assertEqual(path.read_bytes(),self.trees[n][p].data)
        self.assertEqual(self.action('restore',apply=False)['count'],0)

    def test_select_one_and_reject_unknown(self):
        with self.assertRaises(ValueError):
            self.action(only='../outside')
        self.assertEqual(self.action(only=self.a)['count'],5)
        self.assertTrue((self.base/self.b/'result.json').exists())
        self.assertEqual(self.action('restore',only=self.a)['count'],5)

    def test_interrupted(self):
        self.first.unlink()
        (self.base/self.a/'result.json').unlink()
        with self.assertRaises(ValueError):
            self.action()
        fix=self.action('restore',apply=False)
        self.assertEqual(set(fix['repair_directories'][self.a]),{'','compiled'})
        self.assertEqual(self.action('restore')['count'],2)
        self.assertEqual(metadata(self.first),self.originals[self.a]['compiled/Reuse.json'])

    def test_stop_mid_change(self):
        before=os.unlink
        count=0
        def fail(item,**kwargs):
            nonlocal count
            count+=int(not item.startswith('.reuse-review-'))
            if count==3:
                raise OSError('interrupted')
            return before(item,**kwargs)
        with patch.object(os,'unlink',fail):
            with self.assertRaises(OSError):
                self.action()
        self.assertEqual(self.action('restore')['count'],2)
        self.assertEqual(self.action(apply=False)['count'],10)

    def test_current_input_modified(self):
        (self.base/self.b/'Reuse.vo').write_bytes(b'change')
        with self.assertRaises(ValueError):
            self.action()
        self.assertTrue(self.first.is_file())

    def test_missing_original_output(self):
        (self.base/self.b/'Fresh.vo').unlink()
        with self.assertRaises(ValueError):
            self.action()
        self.assertTrue(self.first.is_file())

    def test_missing_retained_marker(self):
        (self.base/self.b/'compiled/Fresh.json').unlink()
        with self.assertRaises(ValueError):
            self.action()
        self.assertTrue(self.first.is_file())

    def test_restaged_source(self):
        (self.base/self.b/'Reuse.v').write_bytes(b'Reuse source')
        with self.assertRaises(ValueError):
            self.action()
        self.assertTrue(self.first.is_file())

    def test_restored_object(self):
        (self.base/self.a/'Another.vo').write_bytes(b'Another')
        with self.assertRaises(ValueError):
            self.action()

    def test_catalog_wrong(self):
        self.objects[self.a]['Another.vo']='0'*64
        with self.assertRaises(ValueError):
            self.action()

    def test_protect_object_input(self):
        self.objects[self.a]['Reuse.vo']=digest(b'Reuse')
        with self.assertRaisesRegex(ValueError,'command input'):
            self.action()

    def test_metadata_changed(self):
        self.first.chmod(0o600)
        with self.assertRaises(ValueError):
            self.action()

    def test_link(self):
        os.link(self.first,self.temp/'alias')
        with self.assertRaises(ValueError):
            self.action()

    def test_symlink(self):
        self.first.rename(self.temp/'data')
        self.first.symlink_to(self.temp/'data')
        with self.assertRaises((ValueError,OSError)):
            self.action()

    def test_symlink_compiled(self):
        p=self.first.parent
        p.rename(self.temp/'moved')
        p.symlink_to(self.temp/'moved',target_is_directory=True)
        with self.assertRaises((ValueError,OSError)):
            self.action()

    def test_aliased_build(self):
        p=self.first.parent.parent
        p.rename(self.temp/'moved')
        p.symlink_to(self.temp/'moved',target_is_directory=True)
        with self.assertRaises((ValueError,OSError)):
            self.action()

    def test_readback_conflict(self):
        self.action()
        before=tool.publish
        def conflict(parent,leaf,*a,**kw):
            os.close(os.open(leaf,os.O_WRONLY|os.O_CREAT|os.O_EXCL,0o600,dir_fd=parent))
            before(parent,leaf,*a,**kw)
        with patch.object(tool,'publish',conflict):
            with self.assertRaises(FileExistsError):
                self.action('restore')

    def test_recovery_probe_before_unlink(self):
        with patch.object(tool,'publish',side_effect=OSError('unavailable')):
            with self.assertRaises(OSError):
                self.action()
        self.assertTrue(self.first.is_file())

    def test_protect_recovery_space(self):
        self.action()
        old=os.fstatvfs
        def no_room(fd):
            fields=list(old(fd))
            fields[4]=0
            return os.statvfs_result(fields)
        with patch.object(os,'fstatvfs',no_room):
            with self.assertRaisesRegex(ValueError,'insufficient space'):
                self.action('restore')

    def test_wrong_plan_git(self):
        self.publications[tool.plan_path(self.generation)]=b'changed'
        with self.assertRaisesRegex(ValueError,'Git publication'):
            self.action()

    def test_changed_archive_git(self):
        name='build.tar.gz' if self.generation==4 else 'build.retry.xz'
        self.publications[tool.EVIDENCE/self.b/name]=b'changed'
        with self.assertRaisesRegex(ValueError,'Git publication'):
            self.action()
        self.assertTrue(self.first.is_file())

    def test_changed_source_plan(self):
        (self.repo/self.folder/'plan.json').write_bytes(b'{}')
        with self.assertRaises(ValueError):
            self.action()

    def test_failing_receipt(self):
        (self.base/self.b/'evidence/attempt6/receipt.json').write_bytes(b'{}')
        with self.assertRaises(ValueError):
            self.action()
        self.assertTrue(self.first.is_file())

    def test_proof_lock(self):
        with self.lock.open() as fd:
            fcntl.flock(fd,fcntl.LOCK_EX|fcntl.LOCK_NB)
            with self.assertRaises(BlockingIOError):
                self.action()

    def test_storage_lock(self):
        with archive.directory(self.base) as fd:
            fcntl.flock(fd,fcntl.LOCK_EX|fcntl.LOCK_NB)
            with self.assertRaises(BlockingIOError):
                self.action()

    def test_launch_active(self):
        self.publish(tool.EVIDENCE/'other-demo-v1/driver-start.json',
                     encode(dict(argv=['python3','rocq_incremental.py','--origin',str(self.base/self.a)])))
        with self.assertRaises(FileNotFoundError):
            self.action()
        self.assertTrue(self.first.is_file())

    def test_new_focus_record(self):
        self.publish(tool.EVIDENCE/'other-demo-v1/driver-start.json',
                     encode(dict(argv=['python3','verification/cloud/rocq_focus.py',
                                       '--origin',str(self.base/self.a)])))
        with self.assertRaisesRegex(ValueError,'focused check'):
            self.action()

    def new_launch(self,path,argv):
        ids=dict(driver_pid=55,monitor_pid=44)
        key=self.publish(path/'driver-start.json',encode(dict(
            argv=argv,kind='linux-driver-start',**ids)))
        end=self.publish(path/'driver-exit.json',encode(dict(
            launch_sha256=key,wait_status=0,kind='linux-driver-waitpid',exit_code=0,signal=None,**ids)))
        return key,end

    def test_related_closed_consumer_allows_restore_only(self):
        self.action()
        path=tool.EVIDENCE/'post-retirement-build-v1'
        self.new_launch(path,['python3','rocq_incremental.py','--origin='+str(self.base/self.a)])
        with self.assertRaisesRegex(ValueError,'new or missing direct consumer'):
            self.action()
        self.assertEqual(self.action('restore')['count'],10)

    def test_new_completed_focus_restore_only(self):
        self.action()
        path=tool.EVIDENCE/'new-focus-v1'
        self.new_launch(path,['python3','rocq_focus.py','--origin='+str(self.base/self.a)])
        with self.assertRaisesRegex(ValueError,'focused check'):
            self.action()
        self.assertEqual(self.action('restore')['count'],10)

    def test_missing_prior_launch_stops_restore(self):
        self.action()
        path=tool.EVIDENCE/'old-demo-v1'
        pair=self.new_launch(path,['python3','rocq_incremental.py','--origin',str(self.base/self.a)])
        pin=tool.PINS[self.generation]._replace(launches=digest(encode({path.name:pair})))
        with patch.dict(tool.PINS,{self.generation:pin}),patch.dict(tool.HISTORICAL,
                 {self.generation:{path.name}}):
            tool.launch_inventory(self.generation,self.names,True)
            (self.repo/path/'driver-start.json').unlink()
            with self.assertRaisesRegex(ValueError,'new or missing direct consumer'):
                self.action('restore')

    def test_future_v10_path(self):
        self.new_launch(tool.EVIDENCE/'future-v10',
                        ['python3','rocq_focus.py','--origin='+str(self.base/(self.a+'0'))])
        self.assertEqual(self.action()['count'],10)
        self.assertEqual(self.action('restore')['count'],10)

    def test_pending_unrelated_focus_blocks_restore(self):
        self.action()
        self.publish(tool.EVIDENCE/'next-demo-v1/driver-start.json',
                     encode(dict(argv=['python3','focus_bytes.py'])))
        with self.assertRaises(FileNotFoundError):
            self.action('restore')

    def test_link_failure_before_any_change(self):
        with patch.object(os,'link',side_effect=OSError('denied')) as link:
            with self.assertRaisesRegex(OSError,'denied'):
                self.action()
        self.assertEqual(link.call_count,1)
        self.assertTrue(self.first.is_file())

    def test_probe_cleanup_only_own_inode(self):
        before=tool.publish
        def replace(parent,leaf,*a):
            result=before(parent,leaf,*a)
            os.rename(leaf,'was-probe',src_dir_fd=parent,dst_dir_fd=parent)
            os.close(os.open(leaf,os.O_WRONLY|os.O_CREAT|os.O_EXCL,0o600,dir_fd=parent))
            return result
        with patch.object(tool,'publish',replace):
            with self.assertRaisesRegex(ValueError,'link probe changed'):
                self.action()
        self.assertTrue(self.first.is_file())
        self.assertEqual(len(list((self.base/'recovery').iterdir())),2)

    def test_probe_symlink_directory(self):
        d=self.base/'recovery'
        d.rename(self.temp/'elsewhere')
        d.symlink_to(self.temp/'elsewhere')
        with self.assertRaises(OSError):
            self.action()
        self.assertTrue(self.first.is_file())

    def test_probe_exact_path_cleanup(self):
        self.action()
        self.assertFalse(list((self.base/'recovery').iterdir()))

    def test_new_completed_consumer(self):
        path=tool.EVIDENCE/'new-demo-v1'
        self.new_launch(path,['python3','rocq_incremental.py','--origin',str(self.base/self.a)])
        with self.assertRaisesRegex(ValueError,'new or missing direct consumer'):
            self.action()

    def test_unmatched_pending_driver(self):
        path=tool.EVIDENCE/'new-demo-v1'
        self.publish(path/'driver-start.json',encode(dict(argv=['python3','hol_knot.py'])))
        self.publish(path/'driver-exit.json',encode(dict(
            launch_sha256='f'*64,wait_status=0,kind='linux-driver-waitpid')))
        with self.assertRaisesRegex(ValueError,'unmatched terminal'):
            self.action()

    def test_reject_wrong_prior_check(self):
        (self.repo/self.folder/'checked.json').write_bytes(b'{}')
        with self.assertRaises(ValueError):
            self.action()

    def test_no_manual_plan_override(self):
        self.plan['trials'][self.a]['selection_sha256']='1'*64
        self.pin=self.publish(tool.plan_path(self.generation),encode(self.plan)+b'\n')
        with self.assertRaisesRegex(ValueError,'saved trial'):
            self.action()

    def test_missing_data_in_plan(self):
        self.first.unlink()
        with self.assertRaisesRegex(ValueError,'incomplete original'):
            tool.execute('plan',self.generation)

    def test_no_hidden_targets(self):
        with self.assertRaises(ValueError):
            tool.execute('plan',self.generation,only=self.a)
        with self.assertRaises(ValueError):
            tool.execute('plan',self.generation,apply=True)
        with self.assertRaises(ValueError):
            tool.execute('restore',self.generation,checksum=None)
        with self.assertRaises(ValueError):
            tool.execute('plan',-1)

    def test_changed_marker_same_size(self):
        b=self.first.read_bytes()
        p=self.first.stat()
        self.first.write_bytes(b'X'+b[1:])
        os.utime(self.first,ns=(p.st_atime_ns,p.st_mtime_ns))
        with self.assertRaisesRegex(ValueError,'retained evidence changed'):
            self.action()

    def test_restore_wrong_state(self):
        self.action()
        path=self.base/self.a/'result.json'
        path.write_bytes(b'unrelated writer')
        with self.assertRaises(ValueError):
            self.action('restore')
        self.assertEqual(path.read_bytes(),b'unrelated writer')

    def test_new_proof_while_preflighting(self):
        with patch.object(tool,'quiet',side_effect=[None,None,ValueError('proof')]):
            with self.assertRaisesRegex(ValueError,'proof'):
                self.action()
        self.assertTrue(self.first.is_file())

    def test_active_guard(self):
        for argv in ([b'coqc'],[b'/opt/bin/ocamlrun'],[b'python3',b'-B',b'cloud/rocq_focus.py'],
                     [b'python',b'rocq_incremental.py'],[b'python',b'hol_knot_split.py']):
            self.assertTrue(tool.active(argv))
        self.assertFalse(tool.active([b'/usr/bin/sleep',b'2']))


class Proc(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root=Path(self.temp.name)
        self.proc=self.root/'123123'
        self.proc.mkdir()
        (self.proc/'fd').mkdir()
        (self.proc/'cmdline').write_bytes(b'tail\0-f\0')
        (self.proc/'fd/0').symlink_to('/tmp')
        (self.proc/'cwd').symlink_to('/tmp')
        self.names={'demo-trial-v1'}

    def test_denied_links_keep_cmdline(self):
        with patch.object(os,'readlink',side_effect=PermissionError(errno.EACCES,'denied')):
            tool.quiet(self.names,self.root)
            (self.proc/'cmdline').write_bytes(b'python3\0folder/focus_bytes.py\0')
            with self.assertRaisesRegex(ValueError,'proof driver'):
                tool.quiet(self.names,self.root)

    def test_denied_descriptors_keep_cwd(self):
        with patch.object(Path,'iterdir',side_effect=PermissionError(errno.EACCES,'denied')):
            tool.quiet(self.names,self.root)
            with patch.object(os,'readlink',return_value='/tmp/demo-trial-v1/compiled'):
                with self.assertRaisesRegex(ValueError,'open historical path'):
                    tool.quiet(self.names,self.root)

    def test_denied_cwd_detect_open_file(self):
        def check(p):
            if p.name=='cwd':
                raise PermissionError(errno.EACCES,'denied')
            return '/scratch/demo-trial-v1/result.json'
        with patch.object(os,'readlink',side_effect=check):
            with self.assertRaisesRegex(ValueError,'open historical path'):
                tool.quiet(self.names,self.root)

    def test_other_errors_propagate(self):
        with patch.object(os,'readlink',side_effect=PermissionError(errno.EPERM,'permission')):
            with self.assertRaises(PermissionError):
                tool.quiet(self.names,self.root)
        with patch.object(Path,'read_bytes',side_effect=PermissionError(errno.EACCES,'no cmdline')):
            with self.assertRaises(PermissionError):
                tool.quiet(self.names,self.root)

    def test_command_boundaries(self):
        for cmd in (b'/n/demo-trial-v1/result.json',b'--origin=/n/demo-trial-v1',
                    b'--origin=demo-trial-v1',b'cat /n/demo-trial-v1/compiled/name.json'):
            self.assertTrue(tool.mentions([cmd],self.names))
        for cmd in (b'/n/demo-trial-v10/result.json',b'--origin=/n/demo-trial-v1-work'):
            self.assertFalse(tool.mentions([cmd],self.names))
        for argv in ([b'python3',b'-m',b'rocq_focus'],[b'ocamlopt'],[b'python3',b'driver_exit.py']):
            self.assertTrue(tool.active(argv))

    def test_open_v10_path(self):
        with patch.object(os,'readlink',return_value='/tmp/demo-trial-v10/compiled'):
            tool.quiet(self.names,self.root)


class Retry(Fiction,Scenarios,unittest.TestCase):
    pass


class Full(Fiction,Scenarios,unittest.TestCase):
    generation=4


if __name__=='__main__':
    unittest.main()
