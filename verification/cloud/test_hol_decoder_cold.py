"""Synthetic archive stream and a private fake build only. No Git changes or real proof jobs."""
from contextlib import ExitStack
from copy import deepcopy
import fcntl
from io import BytesIO
import json
import os
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import hol_decoder_cold as t
from hol_decoder_cold import canonical, digest


class Archive:
    def __init__(self, root):
        self.items = {}
        for path in [root,*sorted(root.rglob('*'))]:
            st = path.stat()
            m = tarfile.TarInfo(str(path.relative_to(root.parent)))
            m.uid,m.gid,m.mode,m.mtime = st.st_uid,st.st_gid,st.st_mode & 0o777,st.st_mtime_ns//10**9
            if path.is_dir():
                m.type = tarfile.DIRTYPE
                self.items[m] = None
            else:
                m.size = st.st_size
                self.items[m] = path.read_bytes()

    def __iter__(self):
        return iter(self.items)

    def extractfile(self, member):
        return BytesIO(self.items[member])

    def member(self, path):
        return next(m for m in self if m.name == str(path))


class Decoder(unittest.TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        self.root = Path(stack.enter_context(tempfile.TemporaryDirectory())).resolve()
        self.lock = self.root/'proof.lock'
        self.lock.touch()
        self.repo = self.root/'checkout'
        self.source = self.repo/'verification/cloud/hol_decoder_cold.py'
        self.source.parent.mkdir(parents=True)
        self.source.write_bytes(b'fixture')
        self.build = b = self.root/t.NAME
        b.mkdir(mode=0o700)
        for name in ('runtime-tmp','runtime-home','evidence'):
            (b/name).mkdir(mode=0o700)
        for name in ('a.ml','a.cmo'):
            (b/name).write_bytes(name.encode())
        inputs = {str(b/'a.ml'):digest(b'a.ml')}
        self.lines = []
        commands = []
        self.targets = set()
        self.dirs = []
        for i,label in enumerate(('compile_A','link','ocamlobjinfo','ocamlrun'),1):
            failed = label == 'ocamlrun'
            attempt = t.ATTEMPT if failed else '20261217T11450'+str(i)+'-'+str(i)*32
            folder = b/'evidence'/attempt
            folder.mkdir(mode=0o700)
            self.dirs.append(folder)
            out = {str(b/'a.cmo'):digest(b'a.cmo')} if i == 1 else {}
            req = dict(command=['dummy',label],cwd=str(b),runner_sha256=t.logs.RUNNER,inputs=dict(inputs),
                       expected_outputs=list(out),started_utc='fixture',scope='fixture',schema=1,
                       executable={},policy={},status='not_started',exit_code=None,failure=None,**t.logs.FLAGS)
            local = {k:b'guard' for k in t.REST}
            if failed:
                del local['final-memory.json']
                local['command.log'] = b'live bytes\n\x00\xff'
                self.targets.add(folder/'command.log')
            else:
                self.targets.update(folder/k for k in t.JSON)
            local['request.json'] = canonical(req)
            receipt = dict(req,evidence_files={k:digest(v) for k,v in local.items()})
            if failed:
                receipt.update(status='command_failed',exit_code=2,failure='RuntimeError: nonzero command exit')
            else:
                receipt.update(status=t.pairs.PASSED,exit_code=0,outputs=out)
            local['receipt.json'] = canonical(receipt)
            for name,data in local.items():
                path = folder/name
                path.write_bytes(data)
                path.chmod(0o444)
            row = {k:receipt[k] for k in ('command','cwd','runner_sha256','status','executable')}
            row.update(outputs=out,receipt_sha256=digest(local['receipt.json']),attempt=str(folder),
                       label=label,inputs_sha256=t.mapping_sha(inputs))
            commands.append(row)
            self.lines.append(f"{i} {label} {receipt['status']} {folder}")
            inputs.update(out)
        self.result = dict(commands=commands,inputs=inputs,first=716,last=1001,
                           status='incomplete',**t.logs.FLAGS)
        raw = canonical(self.result)
        (b/'knot-result.json').write_bytes(raw)
        self.archive = Archive(b)
        self.original = {x:x.read_bytes() for x in b.rglob('*') if x.is_file()}
        stack.enter_context(patch.multiple(t.logs,NATIVE=self.root,LOCK=self.lock))
        stack.enter_context(patch.multiple(t,__file__=str(self.source),PREFIX=3,LOCAL=2,
            OUTPUTS=1,INPUTS=2,MEMBERS=len(self.archive.items),RESULT=digest(raw),
            JSON_SIZE=sum(x.stat().st_size for x in self.targets if x.name != 'command.log'),
            LOG_SIZE=len(local['command.log']),RUNTIME_SHA={k:digest(v) for k,v in local.items()}))
        stack.enter_context(patch.object(t,'publication',return_value=(None,self.lines)))
        stack.enter_context(patch.object(t,'inspect',side_effect=lambda archive,cb:cb(self.archive)))
        self.git = stack.enter_context(patch.object(t.cold,'git_bytes'))
        self.plan = t.operation(self.repo,'plan')
        self.manifest = self.repo/t.MANIFEST
        self.manifest.parent.mkdir(parents=True)
        self.manifest.write_bytes(canonical(self.plan))
        self.pin = digest(self.manifest.read_bytes())
        self.log = b/t.LOG
        self.first = self.dirs[0]/'receipt.json'

    def do(self, action='retire', apply=True):
        return t.operation(self.repo,action,self.pin,apply)

    def assert_intact(self):
        self.assertEqual({x:x.read_bytes() for x in self.build.rglob('*') if x.is_file()},self.original)

    def test_roundtrip_preserves_exact_scope(self):
        self.assertEqual(self.plan['files'],7)
        self.assertEqual(self.do('verify',False)['change_files'],0)
        self.assertEqual(self.do(apply=False)['change_files'],7)
        self.assert_intact()
        self.assertEqual(self.do()['change_files'],7)
        self.assertFalse(any(x.exists() for x in self.targets))
        self.assertTrue(all(x.read_bytes() == data for x,data in self.original.items() if x not in self.targets))
        self.assertEqual(self.do()['change_files'],0)
        self.assertEqual(self.do('verify',False)['initially_present'],0)
        self.assertEqual(self.do('restore',False)['change_files'],7)
        self.assertFalse(self.log.exists())
        self.assertEqual(self.do('restore')['change_files'],7)
        self.assertEqual(self.do('restore')['change_files'],0)
        self.assert_intact()
        for k,item in self.plan['copies'].items():
            p = self.build/k
            self.assertEqual(p.stat().st_mtime_ns,item['metadata']['mtime_ns'])
            self.assertEqual(p.stat().st_mode & 0o777,0o444)

    def test_interruption_requires_restore(self):
        original = os.unlink
        def partial(leaf,**kw):
            original(leaf,**kw)
            raise InterruptedError
        with patch.object(t.os,'unlink',side_effect=partial),self.assertRaises(InterruptedError):
            self.do()
        self.assertEqual(self.do('restore')['change_files'],1)
        self.assert_intact()
        self.do()
        original = os.link
        def cut(*args,**kw):
            original(*args,**kw)
            raise InterruptedError
        with patch.object(t.os,'link',side_effect=cut),self.assertRaises(InterruptedError):
            self.do('restore')
        self.assertEqual(self.do('restore')['change_files'],6)
        self.assert_intact()

    def test_changed_live_bytes(self):
        for path in (self.first,self.log,self.dirs[2]/'admission.json',self.build/'a.ml'):
            with self.subTest(path=path):
                st = path.stat()
                path.chmod(0o600)
                path.write_bytes(b'x'*st.st_size)
                path.chmod(st.st_mode & 0o777)
                os.utime(path,ns=(st.st_atime_ns,st.st_mtime_ns))
                with self.assertRaises(ValueError):
                    self.do()
                self.assertTrue(all(x.exists() for x in self.targets))
                path.chmod(0o600)
                path.write_bytes(self.original[path])
                path.chmod(st.st_mode & 0o777)
                os.utime(path,ns=(st.st_atime_ns,st.st_mtime_ns))

    def test_missing_retained_or_unplanned(self):
        self.first.unlink()
        with self.assertRaises(ValueError):
            t.operation(self.repo,'plan')
        (self.dirs[1]/'command.log').unlink()
        with self.assertRaises(ValueError):
            self.do('restore')
        self.assertFalse(self.first.exists())

    def test_unexpected_or_aliased(self):
        extra = self.build/'extra'
        extra.touch()
        with self.assertRaises(ValueError):
            self.do()
        extra.unlink()
        alias = self.root/'alias'
        os.link(self.log,alias)
        with self.assertRaises(ValueError):
            self.do()
        alias.unlink()
        self.log.rename(alias)
        self.log.symlink_to(alias)
        with self.assertRaises(OSError):
            self.do('restore')
        self.assertTrue(alias.exists())

    def test_tampered_or_missing_archive_evidence(self):
        m = self.archive.member(self.log.relative_to(self.root))
        raw = self.archive.items[m]
        for bad in (raw[:-1],raw+b'!',b'x'*len(raw)):
            self.archive.items[m] = bad
            with self.assertRaises(ValueError):
                self.do()
        self.archive.items.pop(m)
        with self.assertRaises(ValueError):
            self.do()
        self.assert_intact()

    def test_foreign_duplicate_or_linked_member(self):
        m = self.archive.member(self.first.relative_to(self.root))
        twin = deepcopy(m)
        self.archive.items[twin] = self.archive.items[m]
        with self.assertRaises(ValueError):
            self.do()
        del self.archive.items[twin]
        name = m.name
        for bad in ('../'+name,'/'+name,t.NAME+'/../request.json','foreign'):
            m.name = bad
            with self.assertRaises(ValueError):
                self.do()
        m.name = name
        for bad in (tarfile.SYMTYPE,tarfile.LNKTYPE,tarfile.FIFOTYPE):
            m.type = bad
            with self.assertRaises(ValueError):
                self.do()
        self.assert_intact()

    def test_invalid_request_chain_or_driver(self):
        row = self.result['commands'][0]
        for key in ('label','inputs_sha256','runner_sha256','attempt','cwd','status'):
            result = deepcopy(self.result)
            result['commands'][0][key] = 'other'
            with self.assertRaises(ValueError):
                t.roster(self.build,result,self.lines)
        req,rc = [json.loads((self.dirs[0]/n).read_bytes()) for n in t.JSON]
        for key in ('command','inputs','cwd','runner_sha256','expected_outputs','policy','proof_acceptance'):
            with self.assertRaises(ValueError):
                t.check_pair(row,{**req,key:'changed'},rc)
        with self.assertRaises(ValueError):
            t.check_pair(row,req,{**rc,'exit_code':2})

    def test_manifest_and_script_must_match(self):
        with self.assertRaises(ValueError):
            t.operation(self.repo,'retire','0'*64,True)
        self.source.write_bytes(b'changed')
        with self.assertRaises(ValueError):
            self.do()
        self.source.write_bytes(b'fixture')
        plan = deepcopy(self.plan)
        plan['copies'].pop(next(iter(plan['copies'])))
        self.manifest.write_bytes(canonical(plan))
        self.pin = digest(self.manifest.read_bytes())
        with self.assertRaises((KeyError,ValueError)):
            self.do()
        self.assert_intact()

    def test_both_locks_required_on_apply(self):
        for path in (self.root,self.lock):
            fd = os.open(path,os.O_RDONLY)
            try:
                fcntl.flock(fd,fcntl.LOCK_EX|fcntl.LOCK_NB)
                with self.assertRaises(BlockingIOError):
                    self.do()
            finally:
                os.close(fd)
        self.assert_intact()

    def test_preflight_and_late_failure(self):
        with patch.object(t,'guard_resource',side_effect=ValueError),self.assertRaises(ValueError):
            self.do()
        self.assert_intact()
        self.do()
        with patch.object(t,'restore_fd',side_effect=OSError),self.assertRaises(OSError):
            self.do('restore')
        self.assertFalse(any(x.exists() for x in self.targets))

    def test_no_clobber_race(self):
        self.do()
        original = os.link
        def insert(*args,**kw):
            os.close(os.open(args[1],os.O_CREAT|os.O_EXCL|os.O_WRONLY,0o600,dir_fd=kw['dst_dir_fd']))
            original(*args,**kw)
        with patch.object(t.os,'link',side_effect=insert),self.assertRaises(FileExistsError):
            self.do('restore')
        live = [x for x in self.targets if x.exists()]
        self.assertEqual(len(live),1)
        self.assertEqual(live[0].read_bytes(),b'')

    def test_forbidden_modes(self):
        for action,pin,apply in [('plan',None,True),('verify',self.pin,True),('retire',None,True),
                                 ('other',self.pin,False),('retire',self.pin,'yes')]:
            with self.assertRaises(ValueError):
                t.operation(self.repo,action,pin,apply)
        self.assert_intact()


if __name__ == '__main__':
    unittest.main()
