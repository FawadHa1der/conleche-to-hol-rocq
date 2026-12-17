"""Use only temporary trees, synthetic object bytes and pinned small text records."""
from contextlib import ExitStack
from copy import deepcopy
import io
import os
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import rocq_audit_objects as t
from rocq_diagnostic_archive import digest, encode, parse, need


class Published(unittest.TestCase):
    def test_publication_pins(self):
        parent = Path(t.__file__).parent
        def read(path,key):
            file = parent/'pins.json' if path == t.PINS and (parent/'pins.json').exists() else t.refused.REPO/path
            data = file.read_bytes()
            need(digest(data)==key,'changed publication')
            return data
        with patch.object(t.refused,'committed',side_effect=read):
            pins = t.load_pins()
            with patch.object(t.refused,'ORIGINS',{t.BOOT:1}), self.assertRaises(ValueError):
                t.load_pins()
        base = read(t.EVIDENCE/'agua-elf-request-rows-v1/plan.json',t.SOURCE)
        names = {}
        for name,keys in pins.items():
            docs = {k:read(t.EVIDENCE/name/k,h) for k,h in keys.items() if k!='build.tar.gz'}
            self.assertEqual(keys['build.tar.gz'],docs['build.tar.gz.sha256'].decode().split()[0])
            plan,_ = t.selection(name,base,docs)
            text = docs['inspect-stop-v3.log' if name==t.STOPPED else 'inspect-finish.log']
            self.assertIn(('Kernel receipt '+t.RECEIPTS[name]).encode(),text.splitlines())
            if name!=t.STOPPED:
                self.assertEqual(keys['kernel-receipt.json'],t.RECEIPTS[name])
                rc = parse(docs['kernel-receipt.json'])
                self.assertEqual(rc['policy'],t.inc.policies(name.removesuffix('-audit-v1')))
                self.assertEqual(len(rc['inputs']),t.COUNTS[name][2])
                self.assertEqual(rc['command'][5:],['ConLeche.'+k for k in parse(plan)['targets']])
                names[name] = {Path(k).name:v for k,v in rc['inputs'].items() if k.endswith('.vo')}
                self.assertEqual(len(names[name]),t.COUNTS[name][0])
        self.assertLessEqual(names[t.LINKED].items(), names[t.ORDERED].items())
        self.assertEqual(sum(row[0] for row in t.COUNTS.values()),23978)
        self.assertEqual(sum(row[3] for row in t.COUNTS.values()),1181824803)


class Storage(unittest.TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        root = Path(stack.enter_context(tempfile.TemporaryDirectory())).resolve()
        self.repo,self.native = root/'repo',root/'native'
        self.native.mkdir()
        (self.repo/t.FOLDER).mkdir(parents=True)
        self.lock = root/'lock'
        self.lock.touch()
        self.stamps = {}
        self.pub = {}
        stack.enter_context(patch.multiple(t,BASE=self.native,DEFAULT_LOCK=self.lock,LIMIT=2048,
                                            COUNTS={},RECEIPTS={},ORIGINS={}))
        stack.enter_context(patch.multiple(t.refused,REPO=self.repo))
        stack.enter_context(patch.object(t,'quiet'))
        stack.enter_context(patch.object(t.cold,'git_bytes'))
        stack.enter_context(patch.object(t,'selection',side_effect=lambda n,b,d:
            ((self.native/n/'source-plan.json').read_bytes(),(self.native/n/'source-pins.json').read_bytes())))
        terminal = t.terminal
        def trial(name,docs,result,receipt,log):
            if name==t.STOPPED:
                reached = ['M'+str(n) for n in range(644)]+['AguaCheckerInlineBatch056']
                result = dict(result,reused_modules=reached+['NotReached'])
            terminal(name,docs,result,receipt,log)
        stack.enter_context(patch.object(t,'terminal',side_effect=trial))
        pins = {}
        for name in t.NAMES:
            pins[name] = self.create(name)
        stack.enter_context(patch.object(t,'load_pins',return_value=pins))
        self.pub[t.EVIDENCE/'agua-elf-request-rows-v1/plan.json']=b'base'
        def committed(path,key):
            data = (self.repo/path).read_bytes() if path==t.MANIFEST else self.pub[path]
            need(digest(data)==key,'publication')
            return data
        stack.enter_context(patch.object(t.refused,'committed',side_effect=committed))
        stack.enter_context(patch.object(t,'SOURCE',digest(b'base')))
        self.plan = t.execute('pack')
        raw = encode(self.plan)+b'\n'
        (self.repo/t.MANIFEST).write_bytes(raw)
        self.pin = digest(raw)
        self.first = self.native/t.LINKED/'A.vo'
        self.last = self.native/t.BOOT/'B.vo'

    def create(self,name):
        stopped = name==t.STOPPED
        root = self.native/name
        root.mkdir()
        def put(key,raw):
            data = raw if isinstance(raw,bytes) else encode(raw)
            path = root/key
            path.parent.mkdir(exist_ok=True,parents=True)
            path.write_bytes(data)
            path.chmod(0o600)
            return digest(data)
        parent = self.native/'source'
        t.ORIGINS[name] = {parent.name:2}
        names = ['A','B']
        sources = {m:put(m+'.v',m.encode()) for m in names}
        modules = {m:dict(sha256=sources[m],imports=[]) for m in names}
        plan = put('source-plan.json',dict(modules=modules,targets=names))
        pins = put('source-pins.json',sources)
        runner = put('controls/linux_job.py',b'supervisor')
        helpers = {str(root/'controls/linux_job.py'):runner}
        ident = put('identity.json',dict(helper_snapshots=helpers,helpers=helpers,
                       profile=name.removesuffix('-audit-v1'),compile_only=False,
                       plan_sha256=plan,source_pins_sha256=pins,
                       origins=[dict(path=str(parent),identity_sha256='parentid')],
                       tool_sha256={'coqchk':'checker'},**t.FLAGS))
        inputs = dict(helpers)
        for leaf,key in [('identity.json',ident),('source-plan.json',plan),('source-pins.json',pins)]:
            inputs[str(root/leaf)] = key
        prior = {str(parent/'identity.json'):'parentid'}
        size = 0
        for m in names:
            data = b'same' if m=='A' else name.encode()
            size += len(data)
            key = put(m+'.vo',data)
            path = root/(m+'.vo')
            st = path.stat()
            self.stamps[path] = (st.st_atime_ns,st.st_mtime_ns)
            inputs[str(path)] = key
            inputs[str(root/(m+'.v'))] = sources[m]
            original = str(parent/'evidence'/m/'receipt.json')
            marker = str(parent/'compiled'/(m+'.json'))
            prior.update({original:'original',marker:'marker',str(parent/(m+'.vo')):key})
            put('compiled/'+m+'.json',dict(module=m,kind='reused_successful_linux_compile',
                origin_marker=dict(path=marker,sha256='marker'),source_sha256=sources[m],
                original_compile_receipt=dict(receipt=original,receipt_sha256='original'),
                object_sha256=key,dependencies={},**t.FLAGS))
        t.COUNTS[name] = (2,2,len(inputs),size)
        calls = []
        for i in range(6):
            failed = stopped and i==5
            folder = 'evidence/'+str(i)+'/'
            args = [str(self.native/'opam/conleche-linux/bin/coqchk'),'-o','-R','.','ConLeche',
                    'ConLeche.A','ConLeche.B'] if i==5 else ['preflight']
            req = dict(cwd=str(root),command=args,runner_sha256=runner,
                       executable=dict(path=args[0],sha256='checker'),policy=t.inc.policies(name.removesuffix('-audit-v1')),
                       inputs=inputs if i==5 else {},expected_outputs=[],status='not_started',
                       failure=None,exit_code=None,**t.FLAGS)
            summary = 'CONTEXT SUMMARY\n'+''.join('* '+k+' <none>\n' for k in t.inc.fresh.CATEGORIES)
            if failed:
                log = ''.join('Checking library: ConLeche.M'+str(n)+'\n' for n in range(644))
                log += 'Checking library: ConLeche.AguaCheckerInlineBatch056\n'
            else:
                log = 'Checking library: ConLeche.A\nChecking library: ConLeche.B\n'+summary
            ev = {k:put(folder+k,b'fixture') for k in ['admission.json','samples.jsonl']}
            if not failed:
                ev['final-memory.json'] = put(folder+'final-memory.json',b'{}')
            ev['request.json'] = put(folder+'request.json',req)
            ev['command.log'] = put(folder+'command.log',log.encode())
            rc = dict(req,status='resource_stopped' if failed else t.PASS,
                      exit_code=-15 if failed else 0,outputs={},evidence_files=ev,
                      failure='RuntimeError: live memory reserve' if failed else None)
            if failed:
                rc.update(leader=dict(pid=1,start_ticks=2),minimum_headroom_bytes=7514669056,
                          stop_action=[dict(pid=1,start_ticks=2,signal=15)])
            path = folder+'receipt.json'
            calls.append(dict(receipt=str(root/path),receipt_sha256=put(path,rc)))
        t.RECEIPTS[name] = calls[-1]['receipt_sha256']
        result = dict(commands=calls,status='failed' if stopped else 'recursive_kernel_checked_not_correspondence_accepted',
                      recursive_kernel_checked=not stopped,compile_only=False,partial_certificate_issued=False,
                      reused_modules=names,failed_modules={},blocked_modules={},compiled_modules=[],
                      origin_metadata_and_artifact_hashes=prior,**t.FLAGS)
        if not stopped:
            result.update(kernel_receipt=calls[-1],assumption_categories=t.inc.fresh.kernel_summary(log))
        result_hash = put('result.json',result)
        buf = io.BytesIO()
        with tarfile.open(fileobj=buf,mode='w:gz') as tar:
            tar.add(root,arcname=name,filter=lambda p: None if p.name.endswith('.vo') else p)
        compressed = buf.getvalue()
        archive_pin = digest(compressed)
        review = ('Result ' if stopped else 'Kernel result ')+result_hash+'\nKernel receipt '+t.RECEIPTS[name]
        review += '\nRequest SHA256 '+ev['request.json']+'\n'
        docs = {'build.tar.gz':compressed,
                'build.tar.gz.sha256':f"{archive_pin}  {t.EVIDENCE/name/'build.tar.gz'}\n".encode(),
                'inspect-stop-v3.log' if stopped else 'inspect-finish.log':review.encode()}
        if not stopped:
            docs['kernel-receipt.json'] = encode(rc)
        self.pub.update({t.EVIDENCE/name/k:v for k,v in docs.items()})
        return {k:digest(v) for k,v in docs.items()}


    def run_action(self,action='retire',apply=True):
        return t.execute(action,self.pin,apply)

    def test_roundtrip(self):
        self.assertEqual(sum(v['objects'] for v in self.plan['parts'].values()),5)
        self.assertGreater(len(self.plan['parts']),1)
        self.assertEqual(self.run_action(apply=False)['changes'],8)
        self.assertTrue(self.first.exists())
        self.assertEqual(self.run_action()['changes'],8)
        self.assertEqual(self.run_action(apply=False)['changes'],0)
        self.assertTrue((self.first.parent/'A.v').exists())
        self.assertTrue((self.last.parent/'compiled/B.json').exists())
        self.assertFalse(self.first.exists() or self.last.exists())
        self.assertEqual(self.run_action('restore')['changes'],8)
        self.assertEqual(self.run_action('verify',False)['initially_present'],8)
        for name,trial in self.plan['trials'].items():
            st = (self.native/name).stat()
            self.assertEqual((st.st_atime_ns,st.st_mtime_ns),(trial['atime_ns'],trial['history']['root_ns']))
        for path,pair in self.stamps.items():
            st = path.stat()
            self.assertEqual((st.st_atime_ns,st.st_mtime_ns),pair)
            self.assertEqual(st.st_mode&0o777,0o600)
            self.assertEqual(st.st_nlink,1)
        self.assertFalse(self.first.samefile(self.native/t.ORDERED/'A.vo'))

    def test_partial_recovery_only(self):
        self.first.unlink()
        old = self.plan['trials'][t.LINKED]['history']['root_ns']
        os.utime(self.first.parent,ns=(old+10,old+10))
        with self.assertRaises(ValueError):
            self.run_action()
        self.assertEqual(self.run_action('restore')['changes'],1)
        self.assertEqual(self.first.parent.stat().st_mtime_ns,old)

    def test_no_overwrite_or_alias(self):
        row = self.plan['trials'][t.LINKED]['objects']['A.vo']
        with t.directory(self.first.parent) as fd,self.assertRaises(FileExistsError):
            t.restore_one(fd,'A.vo',row,b'same')
        os.link(self.last,self.repo/'alias')
        with self.assertRaises(ValueError):
            self.run_action()
        self.assertTrue(self.first.exists())

    def test_wrong_policy(self):
        with patch.object(t.inc,'policies',return_value={}),self.assertRaisesRegex(ValueError,'kernel command'):
            self.run_action()
        self.assertTrue(self.first.exists())

    def test_bad_archive_before_removal(self):
        name = sorted(self.plan['parts'])[-1]
        path = self.repo/t.FOLDER/name
        path.write_bytes(path.read_bytes()[:-1])
        with self.assertRaisesRegex(ValueError,'archive digest'):
            self.run_action()
        self.assertTrue(self.first.exists())

    def test_tamper_stopped_attempt(self):
        file = self.native/t.STOPPED/'evidence/5/receipt.json'
        file.chmod(0o600)
        file.write_bytes(b'changed')
        with self.assertRaisesRegex(ValueError,'historical tree'):
            self.run_action()
        self.assertTrue(self.first.exists())

    def test_wrong_terminal_and_copied_hash(self):
        with patch.dict(t.RECEIPTS,{t.STOPPED:'0'*64}),self.assertRaisesRegex(ValueError,'terminal pin'):
            self.run_action()
        self.last.write_bytes(b'other')
        with self.assertRaisesRegex(ValueError,'audit object'):
            self.run_action()
        self.assertTrue(self.first.exists())

    def test_driver_locks_probe_and_bad_scope(self):
        for action,pin,apply in [('pack',None,True),('verify',self.pin,True),('restore',None,False)]:
            with self.assertRaises(ValueError):
                t.execute(action,pin,apply)
        with self.lock.open('rb') as fd:
            t.fcntl.flock(fd,t.fcntl.LOCK_EX)
            with self.assertRaises(BlockingIOError):
                self.run_action()
        with self.first.open('rb') as fd:
            t.fcntl.flock(fd,t.fcntl.LOCK_SH)
            with self.assertRaises(BlockingIOError):
                self.run_action()
        with patch.object(t,'restore_one',side_effect=OSError),self.assertRaises(OSError):
            self.run_action()
        self.assertTrue(self.first.exists())

    def test_forged_mode_and_manifest(self):
        with self.assertRaises(ValueError):
            t.execute('retire','0'*64,True)
        self.last.chmod(0o644)
        with self.assertRaises(ValueError):
            self.run_action()
        self.assertTrue(self.first.exists())


if __name__=='__main__':
    unittest.main()
