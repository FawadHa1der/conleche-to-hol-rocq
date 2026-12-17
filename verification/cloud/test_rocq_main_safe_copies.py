"""Temporary storage fixtures plus a read-only check of three pinned Git publications."""
from contextlib import ExitStack
import fcntl
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import rocq_main_safe_copies as m
import rocq_superseded_copies as earlier


class Publications(unittest.TestCase):
    """Use published evidence as data. No native trial, Git process or proof job."""
    @classmethod
    def setUpClass(cls):
        def published(path,key):
            raw = (m.refused.REPO/path).read_bytes()
            m.need(m.digest(raw) == key,'wrong static digest')
            return raw
        with patch.object(m,'committed',published):
            cls.records = {name:m.publication(name) for name in m.PINS}
        cls.audited = m.audit(*cls.records[m.AUDIT])
        raw = published(m.EVIDENCE/'main-stop-acquired-copies-v1/index-v2.json',
                        '84b549f7265c7baf4432bb24557b758b813eab5daa92d180b4128d8e37c56e1c')
        cls.sizes = m.parse(raw)['copies']

    @classmethod
    def tearDownClass(cls):
        del cls.records,cls.audited,cls.sizes

    def test_exact_rosters_and_bytes(self):
        self.assertEqual(len(self.audited),1743)
        parent = self.records[m.AUDIT][0]
        for name in m.TARGETS:
            tree,docs = self.records[name]
            objs,selected = m.review(name,tree,docs,parent,self.audited)
            _,_,unit,count,total = m.EXPECTED[name]
            self.assertEqual(len(selected), count)
            self.assertNotIn(unit+'.vo',selected)
            self.assertNotIn('SourceParallelWorkerStopReachable.vo',selected)
            self.assertEqual(sum(self.sizes[k][-1] for k in selected),total)
            for leaf,key in selected.items():
                self.assertEqual(self.sizes[leaf][0],key)
                self.assertEqual(objs[leaf],key)
            root = m.BASE/name
            for ref in m.parse(tree['result.json'].data)['commands']:
                rc = m.parse(tree[str(Path(ref['receipt']).relative_to(root))].data)
                for path in (*rc['inputs'],*rc['expected_outputs']):
                    self.assertNotIn(Path(path).name,selected)
            parent = tree

    def test_changed_admission_receipt_rejected(self):
        tree,docs = self.records[m.RACE]
        root = m.BASE/m.RACE
        result = m.parse(tree['result.json'].data)
        ref = result['commands'][-1]
        path = str(Path(ref['receipt']).relative_to(root))
        rc = m.parse(tree[path].data)
        rc['leader'] = dict(pid=1)
        data = m.encode(rc)
        ref['receipt_sha256'] = m.digest(data)
        changed = {**tree,path:m.archive.Entry(0o600,1,data),
                   'result.json':m.archive.Entry(0o600,1,m.encode(result))}
        with self.assertRaisesRegex(ValueError,'wrong admission refusal'):
            m.review(m.RACE,changed,docs,self.records[m.REACH][0],self.audited)

    def test_bad_origin_or_changed_terminal(self):
        tree,docs = self.records[m.REACH]
        with self.assertRaisesRegex(ValueError,'wrong diagnostic'):
            m.review(m.REACH,tree,docs,self.records[m.RACE][0],self.audited)
        terminal = m.parse(docs['terminal-tool-return.json'])
        terminal['result']['exit_code'] = 1
        with self.assertRaisesRegex(ValueError,'wrong driver'):
            m.review(m.REACH,tree,{**docs,'terminal-tool-return.json':m.encode(terminal)},
                     self.records[m.AUDIT][0],self.audited)

    def test_incomplete_kernel_inputs(self):
        tree,docs = self.records[m.REACH]
        candidates = dict(self.audited)
        for name in list(candidates)[:50]:
            del candidates[name]
        with self.assertRaisesRegex(ValueError,'wrong number'):
            m.review(m.REACH,tree,docs,self.records[m.AUDIT][0],candidates)


class Storage(unittest.TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        self.base = Path(stack.enter_context(TemporaryDirectory())).resolve()
        lock = self.base/'lock'
        lock.touch()
        stack.enter_context(patch.multiple(m,BASE=self.base,DEFAULT_LOCK=lock,
            EXPECTED={n:(4,3,'Fresh',1,4) for n in m.TARGETS}))
        stack.enter_context(patch.object(earlier,'BASE',self.base))
        self.before = {}
        for name in m.PINS:
            root = self.base/name
            root.mkdir()
            for k in ('Copy','Input','Fresh','Unverified'):
                (root/(k+'.vo')).write_bytes(k.encode())
                (root/(k+'.v')).write_bytes(k.encode()+b' source')
            self.before[name] = m.archive.scan(root,objects=True)
        def review(name,*_):
            hashes = self.before[name][1]
            return hashes,{'Copy.vo':hashes['Copy.vo']}
        stack.enter_context(patch.object(m,'publication',side_effect=lambda name:(self.before[name][0],{})))
        stack.enter_context(patch.object(m,'review',side_effect=review))
        stack.enter_context(patch.object(m,'audit',return_value={
            k:(v,'source') for k,v in self.before[m.AUDIT][1].items()}))
        self.plan = m.execute('plan')
        data = m.encode(self.plan)+b'\n'
        self.sha = m.digest(data)
        def committed(path,key):
            m.need(path == m.INDEX and key == self.sha, 'uncommitted index')
            return data
        stack.enter_context(patch.object(m,'committed',side_effect=committed))

    def run_case(self,action='retire',only=None,apply=True):
        return m.execute(action,self.sha,apply,only)

    def check_preserved(self):
        for name,before in self.before.items():
            self.assertEqual(m.archive.scan(self.base/name,objects=True),before)

    def test_dry_run_apply_and_restore(self):
        dry = self.run_case(apply=False)
        self.assertFalse(dry['applied'] or dry['proof_acceptance'] or dry['full_port_complete'])
        self.assertEqual(dry['bytes'],8)
        self.check_preserved()
        self.assertEqual(self.run_case()['bytes'],8)
        for n in m.TARGETS:
            self.assertFalse((self.base/n/'Copy.vo').exists())
            for leaf in ('Fresh.vo','Input.vo','Unverified.vo','Copy.v'):
                self.assertTrue((self.base/n/leaf).exists())
        self.assertEqual(self.run_case()['bytes'],0)
        self.run_case('restore',m.RACE)
        self.assertEqual(self.run_case('restore')['bytes'],4)
        self.check_preserved()
        self.assertEqual(m.execute('plan'),self.plan)

    def test_sibling_not_needed_for_recovery(self):
        self.run_case()
        (self.base/m.REACH).rename(self.base/'absent')
        self.run_case('restore',m.RACE)
        self.assertEqual(m.archive.scan(self.base/m.RACE,objects=True),self.before[m.RACE])

    def test_protected_targets_and_mismatched_plan(self):
        for target in [m.AUDIT,m.refused.MAIN_PARENT,*m.refused.MAIN_PINS,'main-stop-cleanup-v9','../trial']:
            with self.assertRaises(ValueError):
                self.run_case(only=target)
        with self.assertRaisesRegex(ValueError,'uncommitted'):
            m.execute('retire','0'*64,True)
        self.check_preserved()

    def test_precheck_both_trials(self):
        (self.base/m.RACE/'Input.vo').write_bytes(b'changed')
        with self.assertRaisesRegex(ValueError,'input or original'):
            self.run_case()
        self.assertTrue((self.base/m.REACH/'Copy.vo').exists())

    def test_kernel_bytes_must_match(self):
        (self.base/m.AUDIT/'Copy.vo').write_bytes(b'changed')
        with self.assertRaisesRegex(ValueError,'kernel objects'):
            self.run_case()
        self.assertTrue((self.base/m.REACH/'Copy.vo').exists())

    def test_interrupted_recovery(self):
        path = self.base/m.REACH/'Copy.vo'
        path.unlink()
        self.assertEqual(self.run_case('restore')['bytes'],4)
        self.check_preserved()
        self.assertFalse(path.samefile(self.base/m.AUDIT/'Copy.vo'))

    def test_reject_alias(self):
        os.link(self.base/m.REACH/'Copy.vo',self.base/'alias')
        with self.assertRaises(ValueError):
            self.run_case()

    def test_probe_and_storage_locks(self):
        with patch.object(m,'roundtrip',side_effect=OSError),self.assertRaises(OSError):
            self.run_case()
        with m.DEFAULT_LOCK.open('rb') as lock:
            fcntl.flock(lock,fcntl.LOCK_EX)
            with self.assertRaises(BlockingIOError):
                self.run_case()
        with m.directory(self.base) as native:
            fcntl.flock(native,fcntl.LOCK_EX)
            with self.assertRaises(BlockingIOError):
                self.run_case()
        self.check_preserved()


if __name__ == '__main__':
    unittest.main()
