"""Real Zstandard and temporary synthetic evidence. No historical trial, proof jobs or Git."""
from contextlib import ExitStack
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import hol_diagnostic_storage as s
from hol_diagnostic_storage import canonical, digest


class Diagnostic(unittest.TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        self.repo = Path(stack.enter_context(tempfile.TemporaryDirectory())).resolve()
        self.native = self.repo/'native'
        self.native.mkdir()
        self.lock = self.repo/'proof.lock'
        self.lock.touch()
        stack.enter_context(patch.object(s,'LOCK',self.lock))
        stack.enter_context(patch.object(s,'quiet'))
        stack.enter_context(patch.object(s.cold,'git_bytes'))
        root = 'hol-test-next/tmpfake'
        self.build = self.native / root
        self.build.mkdir(parents=True)
        (self.repo/s.FOLDER).mkdir(parents=True)
        raw = (root+'\n').encode()
        (self.repo/s.ROOTS).write_bytes(raw)
        (self.build/'home').mkdir()
        (self.build/'tmp').mkdir()
        def write(path,raw,mode=0o444):
            path.write_bytes(raw)
            path.chmod(mode)
            return digest(raw)
        self.source = self.build/'trial.ml'
        self.byte = self.build/'diagnose.byte'
        self.input = {str(self.source):write(self.source,b'source',0o600)}
        self.products = {
            str(self.byte):write(self.byte,b'trial bytecode'*512,0o700),
            str(self.build/'trial.cmo'):write(self.build/'trial.cmo',b'object',0o600),
            str(self.build/'trial.cmi'):write(self.build/'trial.cmi',b'interface',0o600),
        }
        for i in range(2):
            attempt = self.build/'evidence'/('20261216T05470'+str(i)+'-'+str(i)*32)
            attempt.mkdir(parents=True)
            req = dict(inputs=dict(self.input),expected_outputs=[] if i else list(self.products),
                       cwd=str(self.build),command=['synthetic'],executable={},policy={},runner_sha256='pin',
                       started_utc='now',**s.FLAGS)
            samples = attempt/'samples.jsonl'
            ev = {
                'request.json':write(attempt/'request.json',canonical(req)),
                'samples.jsonl':write(samples,b'samples'),
                'admission.json':write(attempt/'admission.json',b'{}'),
                'command.log':write(attempt/'command.log',b'log'+str(i).encode()),
            }
            if not i:
                ev['final-memory.json'] = write(attempt/'final-memory.json',b'{}')
            receipt = dict(req,evidence_files=ev,status='command_failed' if i else s.PASS,
                           outputs={} if i else self.products,exit_code=2 if i else 0,
                           failure='failure' if i else None)
            write(attempt/'receipt.json',canonical(receipt))
            self.input.update(self.products)
            self.sample = samples
            self.receipt = attempt/'receipt.json'
        self.paths = [self.build,*self.build.rglob('*')]
        self.initial = {}
        for path in self.paths:
            st = path.lstat()
            self.initial[str(path.relative_to(self.native))] = [st.st_size if path.is_file() else None,
                 st.st_mode & 0o777,st.st_mtime_ns]
        selected = {k:v for k,v in self.initial.items() if s.targets(k)}
        stack.enter_context(patch.multiple(s,TRIALS=1,COUNT=len(selected),
             TOTAL=sum(v[0] for v in selected.values()),ROOT_PIN=digest(raw),
             TREE_PIN=s.small(self.initial),FILES_PIN=s.small(selected)))
        self.plan = self.call('pack')
        self.pin = digest(canonical(self.plan))
        (self.repo/s.MANIFEST).write_bytes(canonical(self.plan))

    def call(self,action='retire',apply=False):
        return s.operation(self.repo,self.native,action,None if action=='pack' else self.pin,apply)

    def test_roundtrip_and_modes(self):
        self.assertEqual(self.call()['change_files'],7)
        self.assertTrue(self.byte.exists())
        self.assertEqual(self.call(apply=True)['change_files'],7)
        self.assertFalse(self.byte.exists())
        self.assertTrue(self.source.exists() and self.receipt.exists())
        self.assertEqual(self.call()['change_files'],0)
        self.assertEqual(self.call('verify')['initially_present'],0)
        self.assertEqual(self.call('restore',True)['change_files'],7)
        for p in self.paths:
            st = p.lstat()
            k = str(p.relative_to(self.native))
            rec = self.plan['inventory'][k]
            self.assertEqual((st.st_mode&0o777,st.st_uid,st.st_gid,st.st_mtime_ns),
                             (rec['mode'],rec['uid'],rec['gid'],rec['mtime_ns']))
            if s.targets(k):
                self.assertEqual(st.st_atime_ns,rec['atime_ns'])
                self.assertEqual(digest(p.read_bytes()),rec['sha256'])
        self.assertEqual(self.call('verify')['initially_present'],7)

    def test_interruption_and_renamed_attempt(self):
        self.sample.unlink()
        with self.assertRaises(ValueError):
            self.call(apply=True)
        self.assertEqual(self.call('restore',True)['change_files'],1)
        self.assertEqual(self.sample.read_bytes(),b'samples')
        self.sample.parent.rename(self.sample.parent.with_name('misnamed'))
        with self.assertRaises((KeyError,ValueError)):
            self.call(apply=True)

    def test_probe_and_lock(self):
        with patch.object(s,'restore_one',side_effect=OSError),self.assertRaises(OSError):
            self.call(apply=True)
        self.assertTrue(self.byte.exists())
        with self.lock.open('rb') as lock:
            s.fcntl.flock(lock,s.fcntl.LOCK_EX)
            with self.assertRaises(BlockingIOError):
                self.call(apply=True)
        with self.byte.open('rb') as live:
            s.fcntl.flock(live,s.fcntl.LOCK_SH)
            with self.assertRaises(BlockingIOError):
                self.call(apply=True)

    def test_no_replace_recovery(self):
        with s.directory(self.build) as fd,self.assertRaises(FileExistsError):
            key = str(self.byte.relative_to(self.native))
            s.restore_one(fd,self.byte.name,self.plan['inventory'][key],self.byte.read_bytes())
        with self.assertRaises(FileExistsError):
            self.call('pack')

    def test_altered_archive_and_manifest(self):
        path = self.repo/s.ARCHIVE
        data = path.read_bytes()
        path.write_bytes(data[:-5])
        with self.assertRaises(ValueError):
            self.call(apply=True)
        path.write_bytes(data)
        (self.repo/s.MANIFEST).write_bytes(canonical(dict(self.plan,schema='other')))
        with self.assertRaises(ValueError):
            self.call(apply=True)
        self.assertTrue(self.byte.exists())

    def test_wrong_receipt_and_alias(self):
        os.link(self.byte,self.repo/'alias')
        with self.assertRaises(ValueError):
            self.call(apply=True)
        (self.repo/'alias').unlink()
        self.receipt.chmod(0o644)
        self.receipt.write_bytes(b'{}')
        with self.assertRaises(ValueError):
            self.call(apply=True)
        self.assertTrue(self.byte.exists())

    def test_unsafe_scope(self):
        with self.assertRaises(ValueError):
            self.call('verify',True)
        with self.assertRaises(ValueError):
            s.operation(self.repo,self.native,'pack',apply=True)
        with self.assertRaises(ValueError):
            s.local({},'root/receipt.json')
        with self.assertRaises(ValueError):
            s.local({},'root/file.ml')
        with self.assertRaises(ValueError):
            s.local({},'root/trial.json')


if __name__=='__main__':
    unittest.main()
