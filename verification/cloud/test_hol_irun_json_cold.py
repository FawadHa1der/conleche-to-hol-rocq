"""Synthetic evidence and temporary attempts. No build archives, Git or proof jobs."""
from contextlib import ExitStack
from copy import deepcopy
from io import BytesIO
import json
import os
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import hol_irun_json_cold as t
from hol_irun_json_cold import canonical, digest


class FakeTar:
    def __init__(self, build, folders, payloads):
        self.members = {}
        for path in sorted(folders | payloads.keys()):
            member = tarfile.TarInfo(build.name+('/'+path if path else ''))
            if path in folders:
                member.type = tarfile.DIRTYPE
                self.members[member] = None
                continue
            raw = payloads[path]
            member.size = len(raw)
            member.mode = 0o444
            self.members[member] = raw

    def __iter__(self):
        return iter(self.members)

    def extractfile(self, member):
        return BytesIO(self.members[member])


class Prefix(unittest.TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        self.root = Path(stack.enter_context(tempfile.TemporaryDirectory())).resolve()
        self.lock = self.root/'lock'
        self.lock.touch()
        self.case = t.logs.V2._replace(inputs=2)
        self.build = self.root/self.case.name
        stack.enter_context(patch.multiple(t.logs,V2=self.case,MEMBERS=34,LOCK=self.lock))
        stack.enter_context(patch.multiple(t,PREFIX=3,LOCAL=2))
        self.payloads = {'knot-result.json':b'failed', 'a.ml':b'unit', 'a.cmo':b'output'}
        for leaf in ('request.json','receipt.json','admission.json','samples.jsonl','command.log'):
            self.payloads[str(self.case.runtime/leaf)] = b'protected-'+leaf.encode()
        self.runtime = {p:digest(raw) for p,raw in self.payloads.items()
                        if p.startswith('evidence/') or p == 'knot-result.json'}
        inputs = {str(self.build/'a.ml'):digest(b'unit')}
        commands = []
        for index,label in enumerate(('compile_A','link','ocamlobjinfo')):
            attempt = '20261217T01234'+str(index)+'-'+str(index)*32
            folder = self.build/'evidence'/attempt
            folder.mkdir(parents=True)
            outputs = {str(self.build/'a.cmo'):digest(b'output')} if index == 0 else {}
            req = dict(command=['example'],runner_sha256=t.logs.RUNNER,inputs=dict(inputs),
                       expected_outputs=list(outputs),cwd=str(self.build),started_utc='fixture',
                       scope='fixture',schema=1,policy={},executable={},status='not_started',
                       exit_code=None,failure=None,**t.logs.FLAGS)
            local = {k:b'guard' for k in t.OTHERS}
            local['request.json'] = canonical(req)
            rc = dict(req,outputs=outputs,status=t.PASSED,exit_code=0,
                      evidence_files={k:digest(raw) for k,raw in local.items()})
            local['receipt.json'] = canonical(rc)
            for k,raw in local.items():
                path = folder/k
                path.write_bytes(raw)
                path.chmod(0o444)
                self.payloads[str(path.relative_to(self.build))] = raw
            row = {k:rc[k] for k in ('command','cwd','runner_sha256','executable','outputs','status')}
            row.update(label=label,attempt=str(folder),receipt_sha256=digest(local['receipt.json']),
                       inputs_sha256=digest(json.dumps(inputs,sort_keys=True,separators=(',',':')).encode()))
            commands.append(row)
            inputs.update(outputs)
        (self.build/self.case.runtime).mkdir()
        self.result = dict(commands=commands+[{}],inputs=inputs)
        self.entries,self.dirs,self.paths,self.stages = t.roster(self.build,self.result,self.runtime)
        self.fake = FakeTar(self.build,self.dirs,self.payloads)
        for member in self.fake:
            path = self.root/member.name
            if path.exists():
                st = path.stat()
                member.mode,member.uid,member.gid = st.st_mode & 0o777,st.st_uid,st.st_gid
                member.mtime = st.st_mtime_ns//10**9
        self.first = Path(commands[0]['attempt'])
        self.last = Path(commands[-1]['attempt'])
        stack.enter_context(patch.object(t,'records',return_value=(None,self.result,self.runtime)))
        stack.enter_context(patch.object(t,'inspect',side_effect=lambda archive,build,dirs,paths:
                            t.read_tar(self.fake,build,dirs,paths)))
        stack.enter_context(patch.object(t.cold,'git_bytes'))
        self.plan = t.operation(self.root,self.root,2,'plan')
        self.path = self.root/t.FOLDER/'v2.json'
        self.path.parent.mkdir(parents=True)
        self.path.write_bytes(canonical(self.plan))
        self.pin = digest(self.path.read_bytes())

    def run_action(self,action='retire',apply=True):
        return t.operation(self.root,self.root,2,action,self.pin,apply)

    def test_reversible_and_dry_run(self):
        self.assertEqual(self.plan['files'],6)
        self.assertFalse(self.run_action(apply=False)['applied'])
        self.assertTrue((self.first/'receipt.json').exists())
        self.assertEqual(self.run_action()['change_files'],6)
        self.assertEqual(set(os.listdir(self.first)),set(t.OTHERS))
        self.assertEqual(self.run_action(apply=False)['change_files'],0)
        self.assertEqual(self.run_action('verify',False)['initially_present'],0)
        self.assertEqual(self.run_action('restore')['change_files'],6)
        for name,row in self.plan['attempts'].items():
            folder = self.build/'evidence'/name
            self.assertEqual(folder.stat().st_mtime_ns,row['directory']['mtime_ns'])
            for k in t.PREFIX_FILES:
                with (folder/k).open('rb') as stream:
                    self.assertEqual(t.file_meta(stream),row[k]['metadata'])
                    self.assertEqual(digest(stream.read()),row[k]['sha256'])

    def test_interrupt_during_removal_and_after_last_restore(self):
        (self.first/'request.json').unlink()
        old = self.plan['attempts'][self.first.name]['directory']['mtime_ns']
        os.utime(self.first,ns=(old+1,old+1))
        with self.assertRaises(ValueError):
            self.run_action()
        self.assertEqual(self.run_action('restore')['change_files'],1)
        os.utime(self.first,ns=(old+2,old+2))
        report = self.run_action('restore')
        self.assertEqual((report['change_files'],report['directory_repairs']),(0,1))
        self.assertEqual(self.first.stat().st_mtime_ns,old)

    def test_no_replace_and_changed_target(self):
        path = self.first/'request.json'
        with t.directory(self.first) as fd, self.assertRaises(FileExistsError):
            t.restore_one(fd,'request.json',b'other',self.plan['attempts'][self.first.name]['request.json']['metadata'])
        data = path.read_bytes()
        self.assertNotEqual(data,b'other')
        path.chmod(0o644)
        with self.assertRaisesRegex(ValueError,'metadata'):
            self.run_action()

    def test_reject_unapproved_or_corrupt_archived_data(self):
        key = 'evidence/'+self.last.name+'/receipt.json'
        member = next(m for m in self.fake if m.name.endswith(key))
        self.fake.members[member] = self.fake.members[member].replace(b'example',b'damaged')
        with self.assertRaisesRegex(ValueError,'receipt or evidence'):
            self.run_action()
        self.assertTrue((self.first/'receipt.json').exists())
        member.type = tarfile.SYMTYPE
        with self.assertRaisesRegex(ValueError,'unexpected'):
            self.run_action()
        member.type = tarfile.REGTYPE
        member.name = self.build.name+'/../evil'
        with self.assertRaisesRegex(ValueError,'unexpected'):
            self.run_action()

    def test_wrong_request_or_out_of_order(self):
        hashes,_,data = t.read_tar(self.fake,self.build,self.dirs,self.paths)
        name = self.first.name
        key = 'evidence/'+name+'/request.json'
        data[key] = canonical(dict(json.loads(data[key]),policy={'changed':1}))
        with self.assertRaisesRegex(ValueError,'request mismatch'):
            t.verify_prefix(self.result,self.entries,self.stages,self.runtime,hashes,data)
        reverse = dict(reversed(list(self.entries.items())))
        with self.assertRaisesRegex(ValueError,'receipt or evidence'):
            t.verify_prefix(self.result,reverse,self.stages,self.runtime,hashes,data)

    def test_retained_files_and_aliases(self):
        path = self.last/'command.log'
        path.chmod(0o644)
        path.write_bytes(b'changed')
        with self.assertRaisesRegex(ValueError,'retained evidence'):
            self.run_action()
        self.assertTrue((self.first/'receipt.json').exists())
        path.write_bytes(b'guard')
        os.link(self.last/'receipt.json',self.root/'alias')
        with self.assertRaisesRegex(ValueError,'unsafe attempt'):
            self.run_action()

    def test_roster_refusals(self):
        for bad in (str(self.build/self.case.runtime),str(self.root/'foreign'),str(self.first)):
            result = deepcopy(self.result)
            result['commands'][1]['attempt'] = bad
            with self.assertRaisesRegex(ValueError,'pre-runtime'):
                t.roster(self.build,result,self.runtime)
        result = deepcopy(self.result)
        result['inputs'][str(self.first/'request.json')] = 'a'*64
        with self.assertRaisesRegex(ValueError,'evidence input'):
            t.roster(self.build,result,self.runtime)

    def test_lock_and_manifest(self):
        with self.lock.open('rb') as lock:
            t.fcntl.flock(lock,t.fcntl.LOCK_EX)
            with self.assertRaises(BlockingIOError):
                self.run_action()
        self.path.write_bytes(canonical(dict(self.plan,generation=1)))
        with self.assertRaisesRegex(ValueError,'changed publication'):
            self.run_action()
        self.pin = digest(self.path.read_bytes())
        with self.assertRaisesRegex(ValueError,'generation'):
            self.run_action()

    def test_preflight_fails_before_mutation(self):
        (self.last/'request.json').chmod(0o644)
        (self.last/'request.json').write_bytes(b'changed')
        (self.last/'request.json').chmod(0o444)
        with self.assertRaises(ValueError):
            self.run_action()
        self.assertTrue((self.first/'receipt.json').exists())

    def test_refuse_unapproved_actions(self):
        for generation,action,pin,apply in [(3,'plan',None,False),(True,'plan',None,False),
                 (2,'retire',None,True),(2,'verify',self.pin,True),(1,'plan',None,True)]:
            with self.assertRaisesRegex(ValueError,'unsupported'):
                t.operation(self.root,self.root,generation,action,pin,apply)


class Published(unittest.TestCase):
    """Verify scope using only existing public text and the separately saved runtime request."""

    def test_reviewed_attempts_and_no_consumers(self):
        repo = Path(t.logs.__file__).resolve().parents[2]
        self.assertEqual(digest(Path(t.logs.__file__).read_bytes()),t.HELPER)
        self.assertEqual(t.logs.sha_helper(),t.logs.HELPER)
        for generation in (1,2):
            case = t.logs.reviewed(t.logs.NAME if generation == 1 else t.logs.V2.name)
            manifest = (repo/case.manifest).read_bytes()
            self.assertEqual(digest(manifest),t.LOG_PLANS[generation])
            runtime = json.loads(manifest)['evidence_sha256']
            folder = repo/t.cold.EVIDENCE/case.name
            driver = (folder/'driver.log').read_bytes()
            wait = (folder/'driver-exit.json').read_bytes()
            self.assertEqual(digest(wait),case.pins['driver-exit.json'])
            self.assertEqual(digest(driver),json.loads(wait)['log_sha256'])
            raw = t.logs.gzip.decompress((folder/'request.gz').read_bytes())
            self.assertEqual(digest(raw),case.request)
            request = json.loads(raw)
            build = Path(request['cwd'])
            commands = []
            for line in driver.decode().splitlines()[1:140]:
                number,label,status,attempt = line.split()
                self.assertEqual(int(number),1+len(commands))
                commands.append(dict(label=label,status=status,attempt=attempt,cwd=str(build),
                                     runner_sha256=t.logs.RUNNER,receipt_sha256='a'*64))
            self.assertEqual(commands[-1]['attempt'],str(build/case.runtime))
            self.assertEqual(commands[-1]['status'],'command_failed')
            attempts,dirs,paths,stages = t.roster(build,dict(commands=commands,inputs=request['inputs']),runtime)
            self.assertEqual((len(attempts),len(dirs)+len(paths),len(stages)),(138,3134,2157))
            self.assertFalse({str(build/path) for path in paths-stages.keys()} & request['inputs'].keys())



if __name__ == '__main__':
    unittest.main()
