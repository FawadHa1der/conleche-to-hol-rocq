"""Static publication checks and isolated fixture tests. No live builds or Git."""
from contextlib import ExitStack
import fcntl
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import rocq_worker_eq_copies as e
import rocq_worker_guard_copies as g
import rocq_superseded_copies as earlier
from test_rocq_staged_sources import checked_tree
from rocq_diagnostic_archive import digest, encode, parse, need


def published(path,key):
    # In scratch, use the proposed manifest beside this test.
    file = Path(e.__file__).with_name('manifest.json') if path == e.MANIFEST else None
    if file is None or not file.exists():
        file = Path(g.__file__).resolve().parents[2]/path
    raw = file.read_bytes()
    need(digest(raw) == key,'changed static publication')
    return raw


class Publications(unittest.TestCase):
    def test_archived_selection(self):
        with patch.object(g,'committed',published):
            manifest = e.review()
            rc = parse(published(g.EVIDENCE/g.AUDIT/'kernel-receipt.json',g.AUDIT_PINS['kernel-receipt.json']))
            audited = {Path(p).name:(h,rc['inputs'][p[:-1]]) for p,h in rc['inputs'].items()
                       if p.endswith('.vo')}
            _,base = g.retry.read_base(published(g.BASE_ARCHIVE,g.retry.V4))
            parents = {e.ENTRY:e.record(e.ENTRY,manifest,base)[0]}
            expected = {}
            for n in (e.EQ1,e.EQ2,e.EQ3,e.STORES):
                tree,result = e.record(n,manifest,base)
                e.validate_parents(n,tree,result,parents,audited)
                if n == e.EQ3:
                    for k,h in expected.items():
                        marker = parse(tree['compiled/'+k[:-3]+'.json'].data)
                        self.assertEqual(audited[k],(marker['object_sha256'],marker['source_sha256']))
                    with self.assertRaises(ValueError):
                        e.eligible(n,tree,audited)
                    continue
                selected = e.eligible(n,tree,audited)
                self.assertEqual(len(selected),e.COUNTS[n])
                self.assertFalse(set(selected) & {m+'.vo' for m in result['compiled_modules']})
                for ref in result['commands']:
                    path = str(Path(ref['receipt']).relative_to(g.BASE/n))
                    rc = parse(tree[path].data)
                    self.assertFalse(set(selected) & {Path(k).name for k in
                        [*rc['inputs'],*rc['expected_outputs'],*rc.get('outputs',{})]})
                with self.assertRaisesRegex(ValueError,'different reviewed selection'):
                    e.eligible(n,tree,{})
                if n in (e.EQ1,e.EQ2):
                    parents[n] = tree
                    expected.update(selected)
                if n == e.EQ2:
                    with self.assertRaisesRegex(ValueError,'wrong parent identity'):
                        e.validate_parents(n,tree,result,{e.EQ1:tree},audited)

    def test_excludes_older_batches_and_origins(self):
        with patch.object(g,'committed',published):
            self.assertEqual(e.review()['superseded'].keys(),set(e.TARGETS))
            with patch.object(g,'PROTECTED',{e.EQ1}),self.assertRaises(ValueError):
                e.review()


class Objects(unittest.TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        self.root = Path(stack.enter_context(TemporaryDirectory())).resolve()
        lock = self.root/'lock'
        lock.touch()
        stack.enter_context(patch.multiple(g,BASE=self.root,DEFAULT_LOCK=lock))
        stack.enter_context(patch.object(e.copies.origins,'BASE',self.root))
        stack.enter_context(patch.object(earlier,'BASE',self.root))
        self.audit = self.root/g.AUDIT
        self.audit.mkdir()
        self.audited = {}
        for m in ('Reuse','Another','Fresh'):
            obj,src = m.encode(),(m+' source').encode()
            self.audited[m+'.vo'] = (digest(obj),digest(src))
            (self.audit/(m+'.vo')).write_bytes(obj)
            (self.audit/(m+'.v')).write_bytes(src)
        self.public = {g.BASE_ARCHIVE:b'fixture'}
        self.trees = {}
        for n in (*e.TARGETS,e.EQ3):
            root = self.root/n
            tree = self.trees[n] = checked_tree(root)
            g.retry.reconstruct(self.root,n,tree)
            for m in ('Reuse','Another','Fresh'):
                (root/(m+'.vo')).write_bytes(m.encode())
            stamp = tree[''].mtime
            os.utime(root,ns=(stamp,stamp))
        self.trees[e.ENTRY] = self.trees[e.EQ3]
        def committed(path,key):
            data = self.public[path]
            need(key == digest(data), 'uncommitted')
            return data
        stack.enter_context(patch.object(g,'committed',side_effect=committed))
        stack.enter_context(patch.object(g.retry,'V4',digest(b'fixture')))
        stack.enter_context(patch.object(g.retry,'read_base',return_value=('base',{})))
        stack.enter_context(patch.object(e,'record',side_effect=lambda n,*args:
            (self.trees[n],parse(self.trees[n]['result.json'].data))))
        stack.enter_context(patch.object(e,'review',return_value={}))
        stack.enter_context(patch.object(e,'validate_parents'))
        stack.enter_context(patch.object(e,'COUNTS',dict.fromkeys(e.TARGETS,1)))
        stack.enter_context(patch.object(g,'recovery',return_value=self.audited))
        self.before = self.snapshot()
        self.plan = e.execute('plan')
        data = self.public[e.PLAN] = encode(self.plan)+b'\n'
        self.sha = digest(data)

    def snapshot(self):
        return {n:g.retry.scan(self.root/n,objects=True) for n in (*e.TARGETS,e.EQ3)}

    def apply(self,action='retire',only=None):
        return e.execute(action,self.sha,True,only)

    def test_dry_run_and_roundtrip(self):
        dry = e.execute('retire',self.sha)
        self.assertFalse(dry['applied'] or dry['proof_acceptance'] or dry['full_port_complete'])
        self.assertEqual(dry['changes'],dict.fromkeys(e.TARGETS,1))
        self.assertEqual(self.before,self.snapshot())
        self.assertEqual(self.apply()['changes'],dry['changes'])
        self.assertEqual(e.execute('retire',self.sha)['bytes'],0)
        sparse = self.snapshot()
        self.assertEqual(sparse[e.EQ3],self.before[e.EQ3])
        for n in e.TARGETS:
            self.assertEqual(sparse[n][0],self.before[n][0])
            self.assertEqual(sparse[n][1].keys(),{'Fresh.vo','Reuse.vo'})
        self.apply('restore')
        self.assertEqual(self.before,self.snapshot())
        self.assertEqual(e.execute('plan'),self.plan)
        self.assertFalse((self.root/e.EQ1/'Another.vo').samefile(self.audit/'Another.vo'))

    def test_recovery_requires_no_other_working_copy(self):
        self.apply()
        for n in (*e.TARGETS,e.EQ3):
            if n != e.EQ2:
                (self.root/n).rename(self.root/('inactive-'+n))
        self.apply('restore',e.EQ2)
        self.assertEqual(g.retry.scan(self.root/e.EQ2,objects=True),self.before[e.EQ2])

    def test_reject_changed_origin_and_fresh_input(self):
        (self.root/e.EQ3/'Another.vo').write_bytes(b'other')
        with self.assertRaisesRegex(ValueError,'altered compiler'):
            self.apply()
        (self.root/e.EQ3/'Another.vo').write_bytes(b'Another')
        for k in ('Fresh.vo','Reuse.vo'):
            path = self.root/e.STORES/k
            data = path.read_bytes()
            path.write_bytes(b'changed')
            with self.assertRaisesRegex(ValueError,'altered compiler'):
                self.apply()
            path.write_bytes(data)
        self.assertTrue((self.root/e.EQ1/'Another.vo').exists())

    def test_reject_changed_audit(self):
        (self.audit/'Another.v').write_bytes(b'changed')
        with self.assertRaisesRegex(ValueError,'source differs'):
            self.apply()
        (self.audit/'Another.v').write_bytes(b'Another source')
        (self.audit/'Another.vo').write_bytes(b'changed')
        with self.assertRaisesRegex(ValueError,'object differs'):
            self.apply()
        self.assertEqual(self.before,self.snapshot())

    def test_reject_wrong_scope_and_plan(self):
        for n in (e.ENTRY,e.EQ3,'../other',*g.PROTECTED,*g.SERIES):
            with self.assertRaises(ValueError):
                self.apply(only=n)
        with self.assertRaises(ValueError):
            e.execute('retire','0'*64,True)
        self.assertEqual(self.before,self.snapshot())

    def test_locks_and_restore_probe(self):
        with g.DEFAULT_LOCK.open('rb') as fd:
            fcntl.flock(fd,fcntl.LOCK_EX)
            with self.assertRaises(BlockingIOError):
                self.apply()
        with g.directory(self.root) as fd:
            fcntl.flock(fd,fcntl.LOCK_EX)
            with self.assertRaises(BlockingIOError):
                self.apply()
        with patch.object(g,'roundtrip',side_effect=OSError),self.assertRaises(OSError):
            self.apply()
        self.assertEqual(self.before,self.snapshot())

    def test_interruption_and_alias(self):
        leaf = self.root/e.STORES/'Another.vo'
        leaf.unlink()
        self.apply('restore',e.STORES)
        self.assertEqual(self.before,self.snapshot())
        os.link(leaf,self.root/'alias')
        with self.assertRaises(ValueError):
            self.apply()


if __name__ == '__main__':
    unittest.main()
