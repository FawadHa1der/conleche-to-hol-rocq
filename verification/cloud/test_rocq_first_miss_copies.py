"""Offline adversarial tests. Never read a proof tree, publication or Git."""
from contextlib import ExitStack
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import rocq_first_miss_copies as s

A,B,C,U = s.A,s.B,s.C,s.ANCHOR
sha,enc = s.digest,s.encode
E = s.archive.Entry
def data(raw):
    return E(0o600,42,raw)


class Roster(unittest.TestCase):
    def test_planning_cannot_modify(self):
        with self.assertRaises(ValueError):
            s.execute('plan',apply=True)

    def test_protected_anchor(self):
        for n in (C,U,'../x'):
            with self.assertRaises(ValueError):
                s.execute('retire','a'*64,True,n)

    def test_consumers(self):
        for n in s.HOLD:
            s.consumer(n,s.argv(n),False)
        s.consumer('future',['--origin',str(s.BASE/C)],False)

    def test_new_reader(self):
        with self.assertRaises(ValueError):
            s.consumer('future',['--origin='+str(s.BASE/A)],False)
        s.consumer('future',['--origin='+str(s.BASE/A)],True)

    def test_focus(self):
        with self.assertRaises(ValueError):
            s.consumer(C,['rocq_focus.py',str(s.BASE/B)],False)

    def test_cross_origin(self):
        with self.assertRaises(ValueError):
            s.consumer(C,['--origin',str(s.BASE/A)],False)

    def test_false_positive(self):
        s.consumer('future',['--build',str(s.BASE/(A+'0'))],False)

    def test_unapproved_inventory(self):
        with self.assertRaises(ValueError):
            s.inventory({'x':1},{'x','y'},{'x':1},'check',None)

    def test_no_preexisting_gaps(self):
        with self.assertRaises(ValueError):
            s.inventory({'x':1},set(),{'x':1},'plan',None)

    def test_protected_missing(self):
        with self.assertRaises(ValueError):
            s.inventory({'x':1,'y':2},{'x'},{'x':1},'restore',{'copies':{'x':1}})

    def test_wrong_hash(self):
        with self.assertRaises(ValueError):
            s.inventory({'x':1},{'x'},{'x':2},'plan',None)

    def test_partial(self):
        picks = {'x':1,'y':2}
        with self.assertRaises(ValueError):
            s.inventory(picks,{'x'},picks,'retire',{'copies':picks})
        self.assertEqual(s.inventory(picks,{'x'},picks,'restore',{'copies':picks}),{'y'})

    def test_bad_saved_roster(self):
        with self.assertRaises(ValueError):
            s.inventory({'x':1},{'x'},{'x':1},'retire',{'copies':{'a':1}})

    def test_false_claims(self):
        plan = s.describe('bb',{A:{'copies':{'x':['a',0o600,1,5]}}})
        self.assertEqual(plan['bytes'],{A:5})
        for k in s.FLAGS:
            self.assertIs(plan[k],False)


class Eligibility(unittest.TestCase):
    def setUp(self):
        self.tree = {}
        self.audited = {}
        self.parent = {'path':str(s.BASE/U),'identity_sha256':'d'*64}
        self.tree['identity.json'] = data(enc({'origins':[self.parent]}))
        for n in ('Input','Expected','Output','Unused','Foreign'):
            m = dict(kind='reused_successful_linux_compile',module=n,source_sha256=sha(b'source'),
                     object_sha256=sha(b'bytes'),dependencies={},original_compile_receipt={'receipt':'r'},
                     origin_marker=dict(path=str(s.BASE/U/'compiled'/(n+'.json')),sha256='c'*64),**s.FLAGS)
            self.tree['compiled/'+n+'.json'] = data(enc(m))
            self.tree[n+'.v'] = data(b'source')
            if n!='Foreign':
                self.audited[n] = ('c'*64,*s.marker(enc(m),n)[1:])
        self.root = s.BASE/A
        self.result = dict(compiled_modules=['New'],reused_modules=[*self.audited,'Foreign'],
                           failed_modules={'Problem':{}},compile_only=True,recursive_kernel_checked=False,
                           partial_certificate_issued=False,status='failed',**s.FLAGS)
        self.receipt = dict(cwd=str(self.root),inputs={str(self.root/'Input.vo'):'p'},
                            expected_outputs=[str(self.root/'Expected.vo')],
                            outputs={str(self.root/'Output.vo'):'p',str(self.root/'New.vo'):'q'})

    def picks(self):
        path = 'evidence/failure/receipt.json'
        self.tree[path] = data(enc(self.receipt))
        self.result['commands'] = [dict(receipt=str(self.root/path),receipt_sha256=sha(enc(self.receipt)))]
        return s.eligible(A,self.tree,self.result,self.audited)

    def test_protect_inputs_outputs(self):
        self.assertEqual(self.picks(),{'Unused.vo':sha(b'bytes')})

    def test_real_failure(self):
        self.result['failed_modules'] = {}
        with self.assertRaises(ValueError):
            self.picks()

    def test_not_a_kernel(self):
        self.result['recursive_kernel_checked'] = True
        with self.assertRaises(ValueError):
            self.picks()

    def test_not_success(self):
        self.result['status'] = 'compiled_diagnostic_not_kernel_checked'
        with self.assertRaises(ValueError):
            self.picks()

    def test_compile_output(self):
        del self.receipt['outputs'][str(self.root/'New.vo')]
        with self.assertRaises(ValueError):
            self.picks()

    def test_foreign_dependency(self):
        self.receipt['inputs']['/var/tmp/x.vo'] = 'x'
        with self.assertRaises(ValueError):
            self.picks()

    def test_tamper_source(self):
        self.tree['Unused.v'] = data(b'changed')
        with self.assertRaises(ValueError):
            self.picks()

    def test_local_original_receipt(self):
        name = 'compiled/Unused.json'
        marker = s.parse(self.tree[name].data)
        marker['original_compile_receipt'] = {'receipt':str(s.BASE/B/'evidence/c/receipt.json')}
        self.tree[name] = data(enc(marker))
        self.audited['Unused'] = s.marker(enc(marker),'Unused')
        with self.assertRaises(ValueError):
            self.picks()

    def test_wrong_original_receipt(self):
        v = list(self.audited['Unused'])
        v[3] = {'receipt':'different'}
        self.audited['Unused'] = tuple(v)
        with self.assertRaises(ValueError):
            self.picks()

    def test_incomplete_lineage(self):
        parent = (self.parent['identity_sha256'],self.audited)
        self.result['compiled_modules'] = []
        with self.assertRaises(ValueError):
            s.lineage(A,self.tree,self.result,parent)
        self.result['reused_modules'].remove('Foreign')
        _,markers = s.lineage(A,self.tree,self.result,parent)
        self.assertEqual(markers.keys(),self.audited.keys())

    def test_dropped_success(self):
        self.tree['identity.json'] = data(enc(dict(origins=[dict(path=str(self.root),identity_sha256='x')])))
        with self.assertRaises(ValueError):
            s.lineage(B,self.tree,dict(compiled_modules=[],reused_modules=[]),('x',self.audited))


class Synthetic(unittest.TestCase):
    def setUp(self):
        self.stack = ExitStack()
        self.addCleanup(self.stack.close)
        self.base = Path(self.stack.enter_context(tempfile.TemporaryDirectory()))
        for n in (U,A):
            (self.base/n/'compiled').mkdir(parents=True,mode=0o700)
            (self.base/n/'X.vo').write_bytes(b'proof object')
            (self.base/n/'X.vo').chmod(0o600)
        self.stack.enter_context(patch.object(s.guard,'BASE',self.base))
        self.native = self.stack.enter_context(s.directory(self.base))
        self.dirs = s.guard.opened(self.stack,(A,U),self.native)
        self.copy = self.base/A/'X.vo'
        self.anchor = self.base/U/'X.vo'
        self.key = sha(b'proof object')
        self.row,self.sigs = self.read()
        st = os.fstat(self.dirs[A][0])
        self.record = dict(root_mtime=st.st_mtime_ns,root_atime=st.st_atime_ns,copies={'X.vo':self.row})

    def read(self,saved=None):
        return s.pair(self.dirs[A][0],self.dirs[U][0],'X.vo',self.key,saved)[1:]

    def change(self,retire,sigs):
        s.update(self.dirs,A,self.record,{'X.vo':sigs},['X.vo'],retire)

    def test_roundtrip(self):
        self.change(True,self.sigs)
        self.assertFalse(self.copy.exists())
        _,sigs = self.read(self.row)
        self.change(False,sigs)
        self.assertEqual(self.copy.read_bytes(),b'proof object')
        self.assertNotEqual(self.copy.stat().st_ino,self.anchor.stat().st_ino)
        self.assertEqual(self.read(self.row)[0],self.row)
        self.assertEqual(self.copy.parent.stat().st_mtime_ns,self.record['root_mtime'])

    def test_missing_unplanned_file(self):
        self.copy.unlink()
        with self.assertRaises(ValueError):
            self.read()

    def test_protect_nonobject(self):
        with self.assertRaises(ValueError):
            s.pair(self.dirs[A][0],self.dirs[U][0],'X.v',self.key)

    def test_no_overwrite(self):
        with self.assertRaises(ValueError):
            self.change(False,self.sigs)
        self.assertEqual(self.copy.read_bytes(),b'proof object')

    def test_changed_anchor(self):
        self.anchor.write_bytes(b'wrong')
        with self.assertRaises(ValueError):
            self.change(True,self.sigs)
        self.assertTrue(self.copy.exists())

    def test_moved_anchor(self):
        self.anchor.parent.rename(self.base/'moved')
        with self.assertRaises(FileNotFoundError):
            self.change(True,self.sigs)

    def test_replaced_copy(self):
        self.copy.rename(self.copy.with_suffix('.old'))
        self.copy.write_bytes(b'proof object')
        self.copy.chmod(self.row[1])
        os.utime(self.copy,ns=(self.row[4],self.row[2]))
        with self.assertRaises(ValueError):
            self.change(True,self.sigs)

    def test_hard_link(self):
        self.copy.unlink()
        self.copy.hardlink_to(self.anchor)
        with self.assertRaises(ValueError):
            self.change(True,self.sigs)

    def test_symlink(self):
        self.copy.unlink()
        self.copy.symlink_to(self.anchor)
        with self.assertRaises(OSError):
            self.change(True,self.sigs)

    def test_bad_metadata(self):
        self.copy.chmod(0o666)
        with self.assertRaises(ValueError):
            self.read()

    def test_racing_writer(self):
        self.change(True,self.sigs)
        _,sigs = self.read(self.row)
        self.copy.write_bytes(b'stranger')
        with self.assertRaises(ValueError):
            self.change(False,sigs)
        self.assertEqual(self.copy.read_bytes(),b'stranger')

    def test_anchor_is_not_a_trial(self):
        with self.assertRaises(ValueError):
            s.update(self.dirs,U,self.record,{'X.vo':self.sigs},['X.vo'],True)

    def test_partial_scan(self):
        fd = self.dirs[A][0]
        plan = dict(modules={'X':dict(path='rocq/X.v')})
        for name,raw in [('source-plan.json',enc(plan)),('X.v',b'v')]:
            (self.base/A/name).write_bytes(raw)
        (self.base/U/'X.v').write_bytes(b'v')
        tree,objects = s.archive.scan_fd(fd,objects=True)
        markers = {'X':(None,self.key,sha(b'v'))}
        with patch.object(s,'source'):
            r,sig,pending = s.inspect(A,self.dirs,tree,markers,objects,'plan',None)
            self.assertEqual(pending,[])
            _,sig,pending = s.inspect(A,self.dirs,tree,markers,objects,'retire',r)
            self.assertEqual(pending,['X.vo'])
            s.update(self.dirs,A,r,sig,pending,True)
            self.assertEqual(s.inspect(A,self.dirs,tree,markers,objects,'retire',r)[2],[])
        os.utime(self.base/A,ns=(111,222))
        with self.assertRaises(ValueError):
            s.inspect(A,self.dirs,tree,markers,objects,'check',r)
        _,sig,pending = s.inspect(A,self.dirs,tree,markers,objects,'restore',r)
        self.assertEqual(pending,['X.vo'])
        s.update(self.dirs,A,r,sig,pending,False)
        self.assertEqual(s.inspect(A,self.dirs,tree,markers,objects,'check',r)[2],[])


if __name__=='__main__':
    unittest.main()
