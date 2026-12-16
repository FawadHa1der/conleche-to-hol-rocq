"""Tiny compile-only fixtures, no compiler invocations and no real archives."""
import json
from pathlib import Path
import tarfile
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import rocq_terminal as t


def put(path,data):
    path.parent.mkdir(exist_ok=True,parents=True)
    raw = data if isinstance(data,bytes) else t.retry.encode(data)
    path.write_bytes(raw)
    return t.digest(raw)


class Terminal(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name)
        self.folder = self.work/'evidence'
        self.folder.mkdir()
        self.build = self.work/'diagnostic'
        self.build.mkdir()
        self.out = self.work/'restored'
        self.out.mkdir()
        self.make()

    def make(self, complete=False):
        b = self.build
        order = ['A','B','C','D']
        graph = {'A':[], 'B':['A'], 'C':['B'], 'D':['A']}
        pins = {n:put(b/(n+'.v'),n.encode()) for n in order}
        flags = t.retry.FLAGS
        modules = {n:dict(sha256=pins[n],imports=graph[n]) for n in order}
        plan = dict(schema=1,module_count=4,targets=['D','C'],modules=modules,order=order,**flags)
        self.plan = put(b/'source-plan.json',plan)
        self.helpers = {k:put(b/'controls'/k,k.encode()) for k in ('rocq_incremental.py','linux_job.py')}
        tools = {k:t.digest(k.encode()) for k in ('coqc','coqdep','ocamlc')}
        snaps = {str(b/'controls'/k):v for k,v in self.helpers.items()}
        identity = dict(schema='rocq_incremental_linux_identity_v1',compile_only=True,
                        compiler_timing=True,keep_going=True, tool_sha256=tools, origins=[],
                        helpers=self.helpers, helper_snapshots=snaps,driver_sha256=self.helpers['rocq_incremental.py'],
                        plan_sha256=self.plan,source_pins_sha256=put(b/'source-pins.json',pins),**flags)
        put(b/'identity.json',identity)
        controls = {**snaps,**{str(b/p):t.batch.sha(b/p) for p in ('source-pins.json','source-plan.json','identity.json')}}
        commands = []
        def run(tool,args,inputs={},target=None,fail=False):
            folder = b/'evidence'/str(len(commands))
            outputs = {} if not target or fail else {str(b/(target+'.vo')):t.batch.sha(b/(target+'.vo'))}
            rq = dict(cwd=str(b),command=['/bin/'+tool]+args,
                      expected_outputs=[str(b/(target+'.vo'))] if target else [],
                      inputs={**controls,**inputs}, executable=dict(sha256=tools[tool]),
                      started_utc='now',policy={},runner_sha256=self.helpers['linux_job.py'],**flags)
            ev = {p:put(folder/p,d) for p,d in [('samples.jsonl',b'{}\n'),('command.log',b'Error:\n' if fail else b'ok'),
                ('admission.json',{}),('request.json',rq),('final-memory.json',{})]}
            rc = dict(rq, schema=1, evidence_files=ev, exit_code=1 if fail else 0,
                      failure='compiler diagnostic' if fail else None,outputs=outputs,
                      status='command_failed' if fail else 'command_passed_not_proof_accepted')
            ref = dict(receipt=str(folder/'receipt.json'),receipt_sha256=put(folder/'receipt.json',rc))
            commands.append(ref)
            return ref
        run('coqc',['--version'])
        run('ocamlc',['-version'])
        run('coqc',['-where'])
        args = ['-R','.','ConLeche',*[n+'.v' for n in order]]
        inp = {str(b/(n+'.v')):pins[n] for n in order}
        put(b/'coqdep.json',dict(order=order,**run('coqdep',['-sort',*args],inp)))
        put(b/'dependency-adjacency.json',dict(imports=graph,**run('coqdep',args,inp)))
        for n in (order if complete else ('A','B','D')):
            name = n+'.v'
            inputs = {str(b/name):pins[n],**{str(b/(d+'.vo')):t.batch.sha(b/(d+'.vo')) for d in graph[n]}}
            fail = n=='B' and not complete
            if not fail:
                obj = put(b/(n+'.vo'),b'object'+n.encode())
            put(b/('.'+n+'.aux'),b'aux'+n.encode())
            put(b/(n+'.glob'),b'glob'+n.encode())
            ref = run('coqc',['-q','-time','-R','.','ConLeche',name],inputs,n,fail)
            if fail:
                failure = ref
            else:
                deps = {d:dict(object_sha256=t.batch.sha(b/(d+'.vo'))) for d in graph[n]}
                put(b/'compiled'/(n+'.json'),dict(kind='compiled',module=n,source_sha256=pins[n],
                       object_sha256=obj,dependencies=deps,resource_policy={},**ref,**flags))
            if n==('D' if complete else 'A'):
                self.prefix = sorted(p for p in b.rglob('*') if p.is_file())
        (b/'empty').mkdir()
        put(b/'.cache',b'cache')
        put(b/'extra.vo.txt',b'near match')
        status = (dict(failed_modules={},compiled_modules=order,blocked_modules={},
                       status='compiled_diagnostic_not_kernel_checked') if complete else
                  dict(failed_modules={'B':failure},compiled_modules=['A','D'],blocked_modules={'C':['B']},
                       status='failed',failure='one source error'))
        put(b/'result.json', dict(schema='rocq_incremental_linux_result_v1',compile_only=True,
             partial_certificate_issued=False,commands=commands,reused_modules=[],
             origin_metadata_and_artifact_hashes={},**status,**t.FLAGS))
        end = 4 if complete else 1
        self.archive = self.folder/f'compiled-0001-{end:04d}.tar.gz'
        self.manifest = self.folder/f'compiled-0001-{end:04d}.json'
        self.prefix_batch(end=end)

    def prefix_batch(self, bad=None, end=1):
        with tarfile.open(self.archive,'w:gz') as tf:
            for p in self.prefix:
                tf.add(p,str(p.relative_to(self.build.parent)),recursive=False)
            if bad is not None:
                tf.addfile(bad)
        put(self.manifest,dict(build=str(self.build),file=self.archive.name,files=len(self.prefix),
            start=1,end=end,last='ABCD'[end-1],new_compiles=end,reused=0,plan_sha256=self.plan,
            sha256=t.batch.sha(self.archive),**t.FLAGS))

    def save(self,**kwargs):
        return t.save(self.build,self.folder,**kwargs)['manifest_sha256']

    def test_success_complete_batch(self):
        self.build = self.work/'success'
        self.folder = self.work/'terminal'
        self.folder.mkdir()
        self.make(complete=True)
        with self.assertRaisesRegex(ValueError,'recorded failure'):
            self.save(preserve_failure=True)
        pin = self.save()
        summary = t.verify(self.folder,pin,stage=self.out,compare=self.build)
        self.assertEqual(summary['through'],4)
        self.assertEqual(summary['unbatched_markers'],0)
        self.assertEqual(summary['additional_files'],3)
        self.assertEqual(summary['accounting']['new'],4)
        self.assertEqual(summary['status'],'compiled_diagnostic_not_kernel_checked')

    def test_restore_includes_aux_hidden_empty_and_all_unbatched_successes(self):
        pin = self.save()
        report = t.verify(self.folder,pin,compare=self.build,stage=self.out)
        self.assertEqual(report['accounting']['new'],2)
        self.assertEqual(report['accounting']['failed'],1)
        self.assertEqual(report['accounting']['blocked'],1)
        self.assertEqual(report['unbatched_markers'],1)
        self.assertFalse(report['proof_acceptance'])
        root = self.out/self.build.name
        self.assertEqual(t.scan(self.build),t.scan(root))
        self.assertFalse(list(root.rglob('*.vo')))
        self.assertEqual((root/'.A.aux').read_bytes(),b'auxA')
        self.assertEqual((root/'B.glob').read_bytes(),b'globB')
        self.assertEqual((root/'D.glob').read_bytes(),b'globD')
        self.assertTrue((root/'empty').is_dir())
        with tarfile.open(self.folder/t.ARCHIVE) as tf:
            members = {m.name for m in tf if m.isfile()}
        self.assertEqual(members,{str(p.relative_to(self.build.parent)) for p in self.build.rglob('*')
                                 if p.is_file() and p not in self.prefix and p.suffix!='.vo'})

    def test_split_batch_and_supplement_hash_pins(self):
        raw = self.archive.read_bytes()
        self.archive.unlink()
        for i,v in enumerate((raw[:77],raw[77:])):
            put(self.folder/(self.archive.name+f'.part-{i:03d}'),v)
        pin = self.save(limit=300)
        report = t.verify(self.folder,pin)
        self.assertGreater(len(report['parts']),1)
        parts = sorted(self.folder.glob('terminal.tar.gz.part-*'))
        parts[0].write_bytes(b'broken')
        with self.assertRaisesRegex(ValueError,'digest'):
            t.verify(self.folder,pin)
        parts[0].unlink()
        with self.assertRaisesRegex(ValueError,'misnumbered'):
            t.verify(self.folder,pin)

    def test_no_overwrites(self):
        pin = self.save()
        with self.assertRaisesRegex(ValueError,'already exists'):
            self.save()
        (self.out/self.build.name).mkdir()
        with self.assertRaises(FileExistsError):
            t.verify(self.folder,pin,stage=self.out)
        with self.assertRaisesRegex(ValueError,'hash mismatch'):
            t.verify(self.folder,'0'*64)

    def test_strict_terminal_guards(self):
        result = self.build/'result.json'
        raw = result.read_bytes()
        result.unlink()
        with self.assertRaisesRegex(ValueError,'wait for result'):
            self.save()
        put(result,dict(json.loads(raw),proof_acceptance=True))
        with self.assertRaisesRegex(ValueError,'identity or status'):
            self.save(preserve_failure=True)
        put(result,raw)
        (self.build/'evidence/6/command.log').write_bytes(b'changed')
        with self.assertRaisesRegex(ValueError,'missing or altered evidence'):
            self.save()
        self.assertFalse((self.folder/t.MANIFEST).exists())

    def test_explicit_preservation_only_on_unexpected_failed_result(self):
        result=self.build/'result.json'
        put(result,dict(json.loads(result.read_bytes()),compiled_modules=['A']))
        with self.assertRaisesRegex(ValueError,'marker'):
            self.save()
        pin = self.save(preserve_failure=True)
        summary = t.verify(self.folder,pin)
        self.assertTrue(summary['preservation_only'])
        self.assertNotIn('accounting',summary)

    def test_resource_stop_after_prefix(self):
        # Model a stop on B before the driver marks B or attempts D.
        b = self.build
        late = b/'evidence/7'
        for p in late.iterdir():
            p.unlink()
        late.rmdir()
        for name in ('compiled/D.json','D.vo','D.glob','.D.aux'):
            (b/name).unlink()
        p = b/'evidence/6/receipt.json'
        h = put(p,dict(json.loads(p.read_bytes()),status='resource_stopped',exit_code=-15,
                       failure='RuntimeError: wall time cap'))
        path = b/'result.json'
        result = json.loads(path.read_bytes())
        result['commands'].pop()
        result['commands'][-1]['receipt_sha256']=h
        put(path,dict(result,failure='command failed',compiled_modules=['A'],failed_modules={},blocked_modules={}))
        pin = self.save()
        report = t.verify(self.folder,pin,stage=self.out,compare=b)
        self.assertEqual(report['accounting']['resource_stop'],'B')
        self.assertFalse(report['preservation_only'])
        self.assertEqual(report['unbatched_markers'],0)

    def test_supplement_cannot_replace_archived_files_or_add_objects(self):
        for denied in ('A.glob','A.vo','D.vo'):
            with self.subTest(denied=denied):
                p = self.folder/t.ARCHIVE
                t.supplement(p,self.build.name,{denied:(0o600,b'tampered')})
                with self.assertRaisesRegex(ValueError,'overlapping|object in supplement'):
                    t.members(self.folder,self.build.name,t.ARCHIVE,t.batch.sha(p),
                              {'A.glob':(0o600,b'glob')},terminal=True)
                p.unlink()

    def test_changed_terminal_and_stale_prefix(self):
        aux = self.build/'.A.aux'
        aux.write_bytes(b'changed')
        with self.assertRaisesRegex(ValueError,'tree differs'):
            self.save()
        aux.write_bytes(b'auxA')
        pin = self.save()
        (self.build/'extra.vo.txt').write_bytes(b'changed')
        with self.assertRaisesRegex(ValueError,'tree differs'):
            t.verify(self.folder,pin,compare=self.build)

    def test_mixed_unpaired_and_tampered_batch(self):
        extra = self.folder/'compiled-0002-0002.tar.gz'
        extra.write_bytes(b'fake')
        with self.assertRaisesRegex(ValueError,'unpaired'):
            self.save()
        extra.unlink()
        part = self.folder/(self.archive.name+'.part-000')
        part.write_bytes(b'part')
        with self.assertRaisesRegex(ValueError,'mixed'):
            self.save()
        part.unlink()
        self.archive.write_bytes(b'tampered')
        with self.assertRaisesRegex(ValueError,'digest'):
            self.save()

    def test_reject_bad_marker_object_or_mode(self):
        put(self.build/'A.vo',b'different')
        self.prefix_batch()
        with self.assertRaisesRegex(ValueError,'wrong batch object'):
            self.save()
        put(self.build/'A.vo',b'objectA')
        self.prefix_batch()
        (self.build/'A.v').chmod(0o400)
        with self.assertRaisesRegex(ValueError,'tree differs'):
            self.save()

    def test_duplicate_or_unsafe_tar(self):
        for bad in ('diagnostic/../x','/diagnostic/abs','another/other','diagnostic/A.v',
                    'diagnostic/a//b','diagnostic/a\\b'):
            with self.subTest(bad=bad):
                self.prefix_batch(tarfile.TarInfo(bad))
                with self.assertRaises(ValueError):
                    self.save()
        for kind in (tarfile.LNKTYPE,tarfile.SYMTYPE,tarfile.FIFOTYPE,tarfile.CHRTYPE):
            info = tarfile.TarInfo('diagnostic/unsafe')
            info.type = kind
            self.prefix_batch(info)
            with self.assertRaisesRegex(ValueError,'unsafe tar type'):
                self.save()

    def test_wrong_manifest_no_overlay_no_links(self):
        q = self.build/'link.vo'
        q.symlink_to('A.vo')
        with self.assertRaisesRegex(ValueError,'unsafe member'):
            self.save()
        q.unlink()
        pin = self.save()
        record = json.loads(self.manifest.read_bytes())
        put(self.manifest,dict(record,extra='forged'))
        with self.assertRaisesRegex(ValueError,'batch pins'):
            t.verify(self.folder,pin,stage=self.out)
        self.assertFalse(list(self.out.iterdir()))

    def test_capture_races_do_not_publish(self):
        original = t.supplement
        for p in (self.build/'.cache',self.manifest,self.archive):
            def mutate(*args):
                original(*args)
                p.write_bytes(b'changed')
            raw = p.read_bytes()
            with patch.object(t,'supplement',side_effect=mutate), self.assertRaises(ValueError):
                self.save()
            p.write_bytes(raw)
            self.assertFalse(list(self.folder.glob('terminal*')))

    def test_interrupted_publication_does_not_commit_or_overwrite(self):
        def interrupt(archive,folder,pin,limit):
            (folder/t.ARCHIVE).write_bytes(b'unfinished')
            raise OSError('simulated interruption')
        with patch.object(t.batch,'publish',side_effect=interrupt), self.assertRaises(OSError):
            self.save()
        with self.assertRaisesRegex(ValueError,'already exists'):
            self.save()
        self.assertFalse((self.folder/t.MANIFEST).exists())
        self.assertEqual((self.folder/t.ARCHIVE).read_bytes(),b'unfinished')


if __name__ == '__main__':
    unittest.main()
