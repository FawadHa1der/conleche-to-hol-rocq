"""Synthetic provisional plans only. No proof or live filesystem access."""
from contextlib import ExitStack
import fcntl
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import rocq_plan_input_cache as c


def write(folder,leaf,raw):
    path = folder/leaf
    path.write_bytes(raw)
    path.chmod(0o600)
    stamp = 1654321000987654321
    os.utime(path,ns=(stamp,stamp))


class PlanInputs(unittest.TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        self.base = Path(stack.enter_context(tempfile.TemporaryDirectory())).resolve()
        self.root = self.base/'recovery/plan-inputs'
        self.root.mkdir(parents=True,mode=0o700)
        self.lock = self.base/'lock'
        self.lock.touch()
        self.docs = {}
        def committed(path,pin):
            data = self.docs[path]
            c.need(c.digest(data) == pin,'changed publication')
            return data
        stack.enter_context(patch.multiple(c,ROOT=self.root,BASE=self.base,
                                           DEFAULT_LOCK=self.lock,committed=committed))
        self.a = 'agua-first-v1'
        self.b = 'x64-rom-v10'
        self.one = self.make(self.a)
        self.two = self.make(self.b,True)
        self.before = self.snapshot()
        self.report = c.execute('plan')
        self.sha = self.publish(self.report)

    def make(self,name,nested=False):
        folder = self.root/name
        folder.mkdir(mode=0o700)
        if nested:
            folder = folder/'inputs'
            folder.mkdir(mode=0o700)
        order = ['Part'+str(n) for n in range(50)]
        pins = {m:c.digest((name+m).encode()) for m in order}
        modules = {m:dict(imports=order[max(0,n-2):n],path='rocq/'+m+'.v',sha256=pins[m])
                   for n,m in enumerate(order)}
        plan = dict(schema=1,module_count=len(order),modules=modules,order=order,
                    targets=order[-1:],**c.FLAGS)
        for leaf,data in zip(c.PAIR,(plan,pins)):
            write(folder,leaf,json.dumps(data,sort_keys=True,indent=2).encode()+b'\n')
        return folder

    def publish(self,report):
        data = c.encode(report)+b'\n'
        pin = c.digest(data)
        self.docs[c.INDEXES/(pin+'.json')] = data
        return pin

    def snapshot(self):
        return {p:(p.read_bytes() if p.is_file() else b'',p.stat().st_mode,p.stat().st_mtime_ns)
                for p in self.root.rglob('*') if not p.name.endswith('.zst')}

    def update(self,action='retire',only=None):
        return c.execute(action,self.sha,only,True)

    def test_dry_roundtrip_nested_and_reuse(self):
        self.assertEqual(self.report['files'],4)
        self.assertGreater(self.report['logical_savings'],0)
        dry = c.execute('retire',self.sha)
        self.assertEqual(dry['files_to_change'],4)
        self.assertFalse(dry['applied'] or dry['proof_acceptance'] or dry['full_port_complete'])
        self.assertEqual(self.before,self.snapshot())
        self.assertEqual(self.update()['files_to_change'],4)
        self.assertEqual(c.execute('verify',self.sha)['pairs'],2)
        self.assertEqual(self.update()['files_to_change'],0)
        for folder in (self.one,self.two):
            self.assertEqual(set(os.listdir(folder)),c.PACKED)
        self.assertEqual(c.execute('restore',self.sha)['files_to_change'],4)
        self.assertEqual(self.update('restore',self.a)['files_to_change'],2)
        self.assertFalse((self.two/'plan.json').exists())
        self.update('restore')
        self.assertEqual(self.snapshot(),self.before)
        c.execute('verify',self.sha)
        self.update()
        self.assertEqual(c.execute('verify',self.sha)['pairs'],2)

    def test_future_batch(self):
        self.update()
        name = 'main-stop-test-v2'
        self.make(name)
        report = c.execute('plan')
        self.assertEqual(report['pairs'].keys(),{name})
        key = self.publish(report)
        self.assertEqual(c.execute('retire',key,apply=True)['files_to_change'],2)
        self.assertEqual(c.execute('verify',self.sha)['pairs'],2)
        self.assertEqual(c.execute('verify',key)['pairs'],1)
        self.assertEqual(c.execute('restore',key,apply=True)['pairs'],1)
        with self.assertRaises(ValueError):
            c.execute('plan')

    def test_changed_raw_or_uncommitted_index(self):
        path = self.two/'pins.json'
        write(self.two,path.name,path.read_bytes()+b' ')
        with self.assertRaises(ValueError):
            self.update()
        self.assertTrue((self.one/'plan.json').exists())
        self.docs[c.INDEXES/(self.sha+'.json')] += b' '
        with self.assertRaisesRegex(ValueError,'changed publication'):
            self.update()

    def test_changed_compressed_data_blocks_restore(self):
        self.update()
        path = self.two/'pins.json.zst'
        data = path.read_bytes()
        for raw in (data[:-1],data+data,bytes([data[0]^1])+data[1:]):
            with self.subTest(size=len(raw)):
                write(self.two,path.name,raw)
                with self.assertRaises(ValueError):
                    self.update('restore')
                self.assertFalse((self.one/'plan.json').exists())
                with self.assertRaises(ValueError):
                    c.execute('verify',self.sha)
        self.assertEqual(self.update('restore',self.a)['files_to_change'],2)

    def test_no_symlinks_or_hardlinks(self):
        path = self.one/'pins.json'
        alias = self.base/'alias'
        os.link(path,alias)
        with self.assertRaises(ValueError):
            self.update()
        path.unlink()
        path.symlink_to(alias)
        with self.assertRaises((OSError,ValueError)):
            self.update()
        (self.root/'agua-other-v1').symlink_to(self.two)
        with self.assertRaises(OSError):
            c.execute('plan',only='agua-other-v1')

    def test_refuse_wrong_names_and_unrelated_files(self):
        for name in ('../a','other','agua-v01','main-a-v0','agua-audit-v2'):
            with self.assertRaises(ValueError):
                self.update(only=name)
        write(self.one,'source-plan.json',b'unrelated file')
        with self.assertRaises(ValueError):
            self.update()
        self.assertEqual(c.execute('plan',exclude=[self.a])['pairs'].keys(),{self.b})
        self.assertTrue((self.one/'source-plan.json').exists())

    def test_missing_raw_and_corrupt_replacement(self):
        (self.one/'plan.json').unlink()
        with self.assertRaisesRegex(ValueError,'both copies'):
            self.update('restore')
        self.assertTrue((self.two/'plan.json').exists())

    def test_after_interruption(self):
        old = c.restore_one
        def fail_after_publishing(*args):
            old(*args)
            raise OSError('interrupted after publish')
        with patch.object(c,'restore_one',side_effect=fail_after_publishing),self.assertRaises(OSError):
            self.update()
        self.assertTrue((self.one/'plan.json').exists())
        self.assertTrue((self.one/'plan.json.zst').exists())
        self.assertEqual(self.update('restore')['files_to_change'],0)
        self.assertEqual(self.snapshot(),self.before)
        self.assertEqual(self.update()['files_to_change'],4)
        self.assertEqual(c.execute('verify',self.sha)['pairs'],2)

    def test_do_not_replace_racing_writer(self):
        self.update()
        original = c.restore_one
        def compete(staging,fd,leaf,attrs,payload):
            write(self.one,leaf,b'new data')
            original(staging,fd,leaf,attrs,payload)
        with patch.object(c,'restore_one',side_effect=compete),self.assertRaises(FileExistsError):
            self.update('restore')
        self.assertEqual((self.one/'plan.json').read_bytes(),b'new data')

    def test_refuse_mismatched_pair(self):
        raw = (self.two/'pins.json').read_bytes()
        write(self.one,'pins.json',raw)
        with self.assertRaises((ValueError,RuntimeError)):
            c.execute('plan')

    def test_locks_and_invalid_flags(self):
        with self.lock.open('rb') as lock:
            fcntl.flock(lock,fcntl.LOCK_EX)
            with self.assertRaises(BlockingIOError):
                self.update()
        with c.directory(self.base) as fd:
            fcntl.flock(fd,fcntl.LOCK_EX)
            with self.assertRaises(BlockingIOError):
                self.update()
        with self.assertRaises(ValueError):
            c.execute('verify',self.sha,apply=True)
        with self.assertRaises(ValueError):
            c.execute('retire',self.sha,exclude=[self.a],apply=True)
        self.assertEqual(self.before,self.snapshot())


if __name__ == '__main__':
    unittest.main()
