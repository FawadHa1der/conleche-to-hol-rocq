"""All fixture trees, archives, locks, receipts and Git commits are private."""
from contextlib import ExitStack
import fcntl
import gzip
import io
import os
from pathlib import Path
import subprocess
import tarfile
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import rocq_staged_sources as s
import rocq_refused_copies as published
import rocq_startup_copies as copies
from rocq_diagnostic_archive import digest, encode, parse, Entry


def checked_tree(root):
    """Construct a failed five-module diagnostic that passes the real archive validator."""
    tree = {}
    def put(path, data=None):
        if data is not None and not isinstance(data, bytes):
            data = encode(data)
        tree[path] = Entry(0o700 if data is None else 0o640, 1623456789012345678, data)
        if data is not None:
            return digest(data)

    for name in ('', 'compiled', 'controls', 'evidence'):
        put(name)
    order = ['Reuse', 'Another', 'Fresh', 'Failure', 'Blocked']
    pins = {m:put(m+'.v', (m+' source').encode()) for m in order}
    imports = {m:[] for m in order}
    imports['Fresh'] = ['Reuse']
    imports['Blocked'] = ['Failure']
    modules = {m:dict(sha256=pins[m], imports=imports[m]) for m in order}
    flags = dict(proof_acceptance=False, full_port_complete=False)
    plan = dict(schema=1, order=order, modules=modules, targets=order,
                module_count=len(order), **flags)
    plan_key = put('source-plan.json', plan)
    pin_key = put('source-pins.json', pins)
    helpers = {f:put('controls/'+f, b'never executed') for f in ('linux_job.py', 'rocq_incremental.py')}
    controls = {str(root/'controls'/f):v for f,v in helpers.items()}
    tools = {t:digest(t.encode()) for t in ('coqc','coqdep','ocamlc')}
    parent = str(root.parent/'old')
    identity = dict(schema='rocq_incremental_linux_identity_v1', compile_only=True,
                    driver_sha256=helpers['rocq_incremental.py'], helpers=helpers,
                    helper_snapshots=controls.copy(), plan_sha256=plan_key,
                    source_pins_sha256=pin_key, tool_sha256=tools, keep_going=True,
                    origins=[dict(path=parent, identity_sha256='b'*64)], **flags)
    ident = put('identity.json', identity)
    controls.update({str(root/'identity.json'):ident, str(root/'source-plan.json'):plan_key,
                     str(root/'source-pins.json'):pin_key})
    objects = {m:digest(m.encode()) for m in order[:3]}
    prior = {parent+'/identity.json':'b'*64}
    for m in order[:2]:
        marker = parent+'/compiled/'+m+'.json'
        ref = parent+'/evidence/'+m+'/receipt.json'
        prior.update({marker:'a'*64, ref:'c'*64, parent+'/'+m+'.vo':objects[m]})
        put('compiled/'+m+'.json',dict(
            module=m, source_sha256=pins[m], object_sha256=objects[m],
            kind='reused_successful_linux_compile', dependencies={},
            origin_marker=dict(path=marker,sha256=prior[marker]),
            original_compile_receipt=dict(receipt=ref,receipt_sha256=prior[ref]), **flags))
    sources = [m+'.v' for m in order]
    options = ['-R','.','ConLeche']
    jobs = [('coqc',['--version']),('ocamlc',['-version']),('coqc',['-where']),
            ('coqdep',['-sort']+options+sources),('coqdep',options+sources),
            ('coqc',['-q']+options+['Fresh.v']),('coqc',['-q']+options+['Failure.v'])]
    commands = []
    for j,(tool,args) in enumerate(jobs):
        folder = 'evidence/attempt'+str(j)
        put(folder)
        inputs, outputs = controls.copy(), []
        if tool == 'coqdep':
            inputs.update({str(root/(m+'.v')):pins[m] for m in order})
        if j >= 5:
            m = args[-1][:-2]
            inputs[str(root/args[-1])] = pins[m]
            inputs.update({str(root/(dep+'.vo')):objects[dep] for dep in imports[m]})
            outputs = [str(root/(m+'.vo'))]
        req = dict(command=['/synthetic/'+tool,*args], cwd=str(root),
                   expected_outputs=outputs, inputs=inputs, executable=dict(sha256=tools[tool]),
                   policy={}, runner_sha256=helpers['linux_job.py'], started_utc='fixture', **flags)
        files = {'request.json':req,'command.log':b'fixture','admission.json':{},'samples.jsonl':b''}
        success = j != 6
        if success:
            files['final-memory.json'] = {}
        ev = {f:put(folder+'/'+f,v) for f,v in files.items()}
        rc = dict(req,schema=1,evidence_files=ev, exit_code=0 if success else 1,
                  status='command_passed_not_proof_accepted' if success else 'command_failed',
                  failure=None if success else 'expected failure',
                  outputs={outputs[0]:objects['Fresh']} if j==5 else {})
        path = folder+'/receipt.json'
        ref = dict(receipt=str(root/path),receipt_sha256=put(path,rc))
        commands.append(ref)
        if j==3:
            put('coqdep.json',dict(order=order,**ref))
        if j==4:
            put('dependency-adjacency.json',dict(imports=imports,**ref))
        if j==5:
            put('compiled/Fresh.json',dict(module='Fresh', kind='compiled',source_sha256=pins['Fresh'],
                object_sha256=objects['Fresh'],dependencies={'Reuse':dict(object_sha256=objects['Reuse'])},
                resource_policy={},**ref,**flags))
    put('result.json', dict(schema='rocq_incremental_linux_result_v1',status='failed',compile_only=True,
        recursive_kernel_checked=False,partial_certificate_issued=False,commands=commands,
        reused_modules=order[:2],compiled_modules=['Fresh'],failed_modules={'Failure':commands[-1]},
        blocked_modules={'Blocked':['Failure']},failure='source error',
        origin_metadata_and_artifact_hashes=prior,**flags))
    s.retry.validate(root.name, tree)
    return tree


class SourceFixtures:
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        self.temp = Path(stack.enter_context(TemporaryDirectory())).resolve()
        self.repo, self.base = self.temp/'repo', self.temp/'native'
        self.repo.mkdir()
        self.base.mkdir()
        lock = self.temp/'proof.lock'
        lock.touch()
        stack.enter_context(patch.multiple(s, BASE=self.base, DEFAULT_LOCK=lock))
        stack.enter_context(patch.object(published,'REPO',self.repo))
        stack.enter_context(patch.object(copies.origins,'EV',self.repo/s.EVIDENCE))
        stack.enter_context(patch.object(copies,'MANIFESTS',self.repo/s.EVIDENCE.parent/'retry-manifests'))
        buf = io.BytesIO()
        with tarfile.open(mode='w',fileobj=buf) as tar:
            root = tarfile.TarInfo('base')
            root.type = tarfile.DIRTYPE
            tar.addfile(root)
        raw = gzip.compress(buf.getvalue())
        stack.enter_context(patch.object(s.retry, 'V4', self.publish(s.BASE_ARCHIVE,raw)))
        base = s.retry.read_base(raw)[1]
        self.a,self.b = 'agua-fixture-source-v1','agua-fixture-source-v2'
        self.trees = {}
        pins = {}
        for name in (self.a,self.b):
            tree = self.trees[name] = checked_tree(self.base/name)
            s.retry.reconstruct(self.base,name,tree)
            archive = s.retry.pack_bytes(base,s.retry.V4,name,tree)
            pins[name] = self.publish(s.EVIDENCE/name/'build.retry.xz',archive)
            self.publish(s.EVIDENCE/name/'archive.json',encode(dict(
                build=name, base_sha256=s.retry.V4, archive_sha256=pins[name],
                **{k:False for k in s.retry.FLAGS})))
        manifest = encode(pins)
        key = digest(manifest)
        self.publish(s.EVIDENCE.parent/'retry-manifests'/(key+'.json'),manifest)
        stack.enter_context(patch.object(s,'MANIFESTS',(key,)))
        self.git('init','-q')
        self.commit('fixtures')
        self.plan = s.execute('plan')
        self.sha = self.publish(s.PLAN,encode(self.plan)+b'\n')
        self.commit('reviewed')
        self.first = self.base/self.a/'Reuse.v'
        self.other = self.base/self.b/'Another.v'

    def publish(self, path, data):
        path = self.repo/path
        path.parent.mkdir(parents=True,exist_ok=True)
        path.write_bytes(data)
        return digest(data)

    def git(self,*args):
        subprocess.run(['git','-c','user.name=Fixture','-c','user.email=test@example.invalid',*args],
                       cwd=self.repo,check=True,env=dict(HOME=str(self.temp),PATH='/usr/bin:/bin',
                                                       GIT_CONFIG_NOSYSTEM='1'))

    def commit(self,label):
        self.git('add','.')
        self.git('commit','-qm',label)

    def run_action(self,action='retire',only=None):
        return s.execute(action,self.sha,True,only)



class Sources(SourceFixtures, unittest.TestCase):
    def test_roundtrip_without_objects_caches_or_source_checkout(self):
        self.assertEqual(s.execute('retire',self.sha)['changes'],{self.a:2,self.b:2})
        self.assertTrue(self.first.exists())
        result = self.run_action()
        self.assertFalse(result['proof_acceptance'] or result['full_port_complete'])
        self.assertEqual(result['bytes'],sum(row['bytes'] for row in self.plan['trials'].values()))
        self.assertFalse(self.first.exists() or self.other.exists())
        for name in (self.a,self.b):
            for leaf in ('Fresh.v','Failure.v','Blocked.v','source-plan.json','controls/linux_job.py'):
                self.assertEqual((self.base/name/leaf).read_bytes(),self.trees[name][leaf].data)
        self.assertEqual(self.run_action()['bytes'],0)
        with self.assertRaisesRegex(ValueError,'incomplete original'):
            s.execute('plan')
        self.run_action('restore',self.a)
        self.assertTrue(self.first.exists())
        self.assertFalse(self.other.exists())
        self.assertEqual(self.run_action('restore')['changes'],{self.a:0,self.b:2})
        self.assertEqual(self.plan,s.execute('plan'))
        for name in (self.a,self.b):
            self.assertEqual(s.retry.scan(self.base/name)[0],self.trees[name])

    def test_published_record_and_reserved_names(self):
        with patch.object(s,'PROTECTED',{self.a}), self.assertRaisesRegex(ValueError,'protected'):
            self.run_action()
        with patch.object(copies.origins,'STARTUP',self.b), self.assertRaisesRegex(ValueError,'reserved'):
            self.run_action()
        self.publish(s.EVIDENCE/self.a/'archive.json',encode({}))
        with self.assertRaisesRegex(ValueError,'published retry mismatch'):
            self.run_action()
        self.assertTrue(self.first.exists())

    def test_recovery_probe_precedes_retirement(self):
        with patch.object(s,'restore_one',side_effect=OSError('rename failure')):
            with self.assertRaisesRegex(OSError,'rename failure'):
                self.run_action()
        self.assertTrue(self.first.exists() and self.other.exists())

    def test_report_root_timestamp_only(self):
        with patch.object(s,'change',side_effect=AssertionError('unnecessary edit')):
            self.assertEqual(self.run_action('restore')['root_mtime_repairs'],[])
        os.utime(self.base/self.b,ns=(1,1))
        report = s.execute('restore',self.sha)
        self.assertEqual(report['root_mtime_repairs'],[self.b])
        self.assertEqual(report['bytes'],0)
        self.assertEqual(self.run_action('restore')['root_mtime_repairs'],[self.b])
        self.assertEqual(self.plan,s.execute('plan'))

    def test_recovery_space(self):
        self.run_action()
        real = os.statvfs(self.base)
        for field in (4,7):
            fields = list(real)
            fields[field] = 0
            with patch.object(os,'fstatvfs',return_value=os.statvfs_result(fields)):
                with self.assertRaisesRegex(ValueError,'insufficient recovery space'):
                    self.run_action('restore')
            self.assertFalse(self.first.exists() or self.other.exists())

    def test_bad_trial_aborts_before_first_change(self):
        self.other.write_bytes(b'changed')
        with self.assertRaises(ValueError):
            self.run_action()
        self.assertTrue(self.first.exists())

    def test_guarded_inputs_and_missing_controls(self):
        for file in ('Fresh.v','Failure.v','Blocked.v','identity.json','compiled/Reuse.json'):
            with self.subTest(file=file):
                path = self.base/self.b/file
                st = path.stat()
                data = path.read_bytes()
                path.unlink()
                with self.assertRaises(ValueError):
                    self.run_action('restore')
                self.assertTrue(self.first.exists())
                path.write_bytes(data)
                path.chmod(st.st_mode & 0o777)
                os.utime(path,ns=(st.st_mtime_ns,st.st_mtime_ns))

    def test_refuse_aliases_and_metadata_drift(self):
        self.other.chmod(0o600)
        with self.assertRaises(ValueError):
            self.run_action()
        self.other.chmod(0o640)
        alias = self.temp/'alias'
        os.link(self.other,alias)
        with self.assertRaises(ValueError):
            self.run_action()
        self.other.unlink()
        self.other.symlink_to(alias)
        with self.assertRaises(ValueError):
            self.run_action()
        self.assertTrue(self.first.exists())

    def test_interrupted_update(self):
        self.first.unlink()
        with self.assertRaises(ValueError):
            self.run_action()
        self.assertEqual(self.run_action('restore')['changes'],{self.a:1,self.b:0})
        self.assertEqual(s.execute('plan'),self.plan)

    def test_wrong_or_uncommitted_plan(self):
        with self.assertRaises(ValueError):
            s.execute('retire','a'*64,True)
        raw = encode(dict(self.plan,base='bad'))+b'\n'
        wrong = self.publish(s.PLAN,raw)
        with self.assertRaisesRegex(ValueError,'Git blob'):
            s.execute('retire',wrong,True)
        self.commit('wrong plan')
        with self.assertRaisesRegex(ValueError,'plan differs'):
            s.execute('retire',wrong,True)
        self.assertTrue(self.first.exists())

    def test_changed_archive_and_manifest(self):
        for path in (s.EVIDENCE/self.b/'build.retry.xz',s.BASE_ARCHIVE,
                     s.EVIDENCE.parent/'retry-manifests'/(s.MANIFESTS[0]+'.json')):
            current = self.repo/path
            data = current.read_bytes()
            current.write_bytes(data+b'changed')
            with self.assertRaises(ValueError):
                self.run_action()
            current.write_bytes(data)
            self.assertTrue(self.first.exists())

    def test_validation_is_required(self):
        tree = self.trees[self.a].copy()
        item = tree['result.json']
        for field, value in [('compile_only',False),('recursive_kernel_checked',True),
                             ('proof_acceptance',True),('status','compiled_diagnostic_not_kernel_checked')]:
            doc = dict(parse(item.data),**{field:value})
            tree['result.json'] = Entry(item.mode,item.mtime,encode(doc))
            with self.assertRaises(ValueError):
                s.sources(self.a,tree)
        tree['result.json'] = item
        tree['Reuse.v'] = Entry(0o640,1,b'wrong')
        with self.assertRaisesRegex(ValueError,'altered staged source'):
            s.sources(self.a,tree)

    def test_existing_objects_are_untouched_and_not_required(self):
        folder = self.base/self.a
        stamp = folder.stat().st_mtime_ns
        obj = folder/'Fresh.vo'
        obj.write_bytes(b'Fresh')
        os.utime(folder,ns=(stamp,stamp))
        st = obj.stat()
        self.run_action('retire',self.a)
        self.assertEqual(obj.read_bytes(),b'Fresh')
        self.assertEqual(s.retry.snapshot(obj.stat()),s.retry.snapshot(st))
        obj.unlink()
        self.run_action('restore',self.a)
        self.assertFalse(obj.exists())
        self.assertEqual(self.plan,s.execute('plan'))

    def test_same_length_tamper_and_nonroot_timestamp_drift(self):
        stamp = self.other.stat().st_mtime_ns
        data = self.other.read_bytes()
        self.other.write_bytes(b'_' * len(data))
        os.utime(self.other,ns=(stamp,stamp))
        with self.assertRaisesRegex(ValueError,'non-object tree changed'):
            self.run_action()
        self.other.write_bytes(data)
        os.utime(self.other,ns=(stamp+1,stamp+1))
        with self.assertRaisesRegex(ValueError,'non-object tree changed'):
            self.run_action('restore')
        self.assertTrue(self.first.exists())

    def test_symlinked_parent_rejected(self):
        d = self.base/self.b
        dest = self.temp/'moved'
        d.rename(dest)
        d.symlink_to(dest, target_is_directory=True)
        with self.assertRaises(OSError):
            self.run_action()
        self.assertTrue(self.first.exists())

    def test_postcheck_detects_unpublished_restore(self):
        self.run_action()
        with patch.object(s,'restore_one'), self.assertRaisesRegex(ValueError,'incomplete source update'):
            self.run_action('restore',self.a)
        self.assertFalse(self.first.exists())
        self.run_action('restore')
        self.assertEqual(self.plan,s.execute('plan'))

    def test_reject_foreign_build_or_bad_command(self):
        for name in ('../path','unreviewed',self.a+'/../other'):
            with self.assertRaises(ValueError):
                self.run_action(only=name)
        with self.assertRaises(ValueError):
            s.execute('plan',apply=True)
        with self.assertRaises(ValueError):
            s.execute('retire')
        with self.assertRaises(ValueError):
            s.execute('unknown',self.sha,True)
        with patch.object(s,'MANIFESTS',s.MANIFESTS*2), self.assertRaises(ValueError):
            self.run_action()

    def test_locks(self):
        with s.DEFAULT_LOCK.open('rb') as stream:
            fcntl.flock(stream,fcntl.LOCK_EX)
            with self.assertRaises(BlockingIOError):
                self.run_action()
        with s.directory(self.base) as native:
            fcntl.flock(native,fcntl.LOCK_EX)
            with self.assertRaises(BlockingIOError):
                self.run_action()

    def test_reject_racing_writer_and_preserve_their_file(self):
        self.run_action()
        publish = s.restore_one
        def compete(staging, fd, leaf, attrs, data):
            (self.base/self.a/leaf).write_bytes(b'other')
            publish(staging,fd,leaf,attrs,data)
        with patch.object(s,'restore_one',compete), self.assertRaises(FileExistsError):
            self.run_action('restore',self.a)
        self.assertEqual((self.base/self.a/'Another.v').read_bytes(),b'other')
        self.assertFalse(self.first.exists())


class LegacySources(SourceFixtures, unittest.TestCase):
    def setUp(self):
        super().setUp()
        stack = ExitStack()
        self.addCleanup(stack.close)
        self.pins = self.plan['archives']
        self.catalogs = {'startup': {self.a+'/build.retry.xz': self.pins[self.a]},
                         'branches': {self.b+'/build.retry.xz': self.pins[self.b]}}
        self.groups = {'startup': (self.a,), 'branches': (self.b, 'x64-main-read-local-v1')}
        stack.enter_context(patch.multiple(copies, BATCHES=self.groups,
                                           archive_pins=self.catalogs.__getitem__))
        self.summary = dict(base_sha256=s.retry.V4, retries=[
            dict(build=self.b, archive_sha256=self.pins[self.b], failed=1,
                 compared=True, full_archive_equal=True, **s.FLAGS),
            dict(build=s.V2_SUCCESS, failed=0, **s.FLAGS)], **s.FLAGS)
        self.entry = dict(build=self.a, base_sha256=s.retry.V4, failed=1,
                          archive_sha256=self.pins[self.a], **s.FLAGS)
        self.records = {
            s.SUMMARY: self.publish(s.EVIDENCE/s.SUMMARY, encode(self.summary)),
            self.a+'/archive.json': self.publish(s.EVIDENCE/self.a/'archive.json', encode(self.entry))}
        stack.enter_context(patch.multiple(s, V2_EARLY=(self.b,),
                                           V2_ARCHIVES=digest(encode(self.pins)),
                                           V2_RECORDS=digest(encode(self.records))))
        self.commit('legacy records')
        self.v2 = s.execute('plan', generation=2)
        self.key = self.publish(s.PLAN_V2, encode(self.v2)+b'\n')
        self.commit('legacy plan')

    def test_same_inputs_different_plans(self):
        self.assertEqual(self.v2['schema'], 2)
        self.assertEqual(self.v2['trials'], self.plan['trials'])
        self.assertNotIn(s.V2_SUCCESS, self.v2['trials'])
        self.assertNotIn('x64-main-read-local-v1', self.v2['trials'])
        self.assertNotEqual(self.sha, self.key)
        with self.assertRaises(ValueError):
            s.execute('retire', self.sha, True, generation=2)
        with self.assertRaises(ValueError):
            s.execute('retire', self.key, True)
        for bad in [True, '2', 0, 3]:
            with self.assertRaises(ValueError):
                s.execute('plan', generation=bad)
        self.assertTrue(self.first.exists() and self.other.exists())

    def test_legacy_partial_roundtrip_preserves_direct_inputs(self):
        self.assertEqual(s.execute('retire', self.key, generation=2)['changes'],
                         {self.a:2, self.b:2})
        self.assertTrue(self.first.exists() and self.other.exists())
        s.execute('retire', self.key, True, self.a, generation=2)
        self.assertFalse(self.first.exists())
        self.assertTrue(self.other.exists())
        for leaf in ('Fresh.v', 'Failure.v', 'Blocked.v', 'source-plan.json', 'result.json'):
            self.assertEqual((self.base/self.a/leaf).read_bytes(), self.trees[self.a][leaf].data)
        s.execute('restore', self.key, True, self.a, generation=2)
        self.assertEqual(s.retry.scan(self.base/self.a)[0], self.trees[self.a])
        self.assertEqual(s.execute('plan', generation=2), self.v2)

    def test_reject_protected_and_unpinned_selection(self):
        with patch.object(s, 'PROTECTED', {self.b}), self.assertRaisesRegex(ValueError, 'protected'):
            s.execute('retire', self.key, True, generation=2)
        with patch.object(copies.origins, 'STARTUP', self.a), self.assertRaisesRegex(ValueError, 'protected'):
            s.execute('retire', self.key, True, generation=2)
        for name in ('agua-worker-nstr-entry-v1', 'agua-worker-nstr-entry-v99', '../other'):
            with patch.dict(self.groups, startup=(name,)), self.assertRaisesRegex(ValueError, 'protected'):
                s.execute('retire', self.key, True, generation=2)
        self.catalogs['startup'][self.a+'/build.retry.xz'] = '0'*64
        with self.assertRaisesRegex(ValueError, 'legacy archive roster'):
            s.execute('retire', self.key, True, generation=2)
        self.assertTrue(self.first.exists() and self.other.exists())

    def test_require_historical_git_blobs_and_exact_summary(self):
        self.summary['retries'][0]['compared'] = False
        self.records[s.SUMMARY] = self.publish(s.EVIDENCE/s.SUMMARY, encode(self.summary))
        with self.assertRaisesRegex(ValueError, 'legacy publication'):
            s.execute('retire', self.key, True, generation=2)
        with patch.object(s, 'V2_RECORDS', digest(encode(self.records))):
            with self.assertRaisesRegex(ValueError, 'Git blob'):
                s.execute('retire', self.key, True, generation=2)
            self.commit('wrong comparison')
            with self.assertRaisesRegex(ValueError, 'legacy comparison'):
                s.execute('retire', self.key, True, generation=2)
        self.assertTrue(self.first.exists() and self.other.exists())

    def test_reject_success_record_and_wrong_base(self):
        for patch_row in (dict(failed=0, resource_stop=None), dict(base_sha256='0'*64),
                          dict(proof_acceptance=True), dict(archive_sha256='1'*64)):
            path = self.a+'/archive.json'
            self.records[path] = self.publish(s.EVIDENCE/path, encode(dict(self.entry, **patch_row)))
            self.commit('changed publication')
            with patch.object(s, 'V2_RECORDS', digest(encode(self.records))):
                with self.assertRaises(ValueError):
                    s.execute('retire', self.key, True, generation=2)
            self.assertTrue(self.first.exists() and self.other.exists())


if __name__ == '__main__':
    unittest.main()
