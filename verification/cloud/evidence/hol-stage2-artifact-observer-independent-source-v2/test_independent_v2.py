"""Independent source checks and exclusively owned guarded /tmp fixtures."""
import ast
import errno
import hashlib
import io
import json
import math
import os
from pathlib import Path,PurePosixPath
import re
import runpy
import stat
import tempfile
from types import SimpleNamespace
import unittest

HERE=Path(__file__).resolve().parent
C=HERE.parents[1]
AUTHOR=HERE.parent/'hol-stage2-artifact-observer-source-v2'
SOURCE=C/'hol_stage2_artifact_observer_v2.py'
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()=='bd9240c00b72f7be9227f7be047847bf71b51f2042fc26f436d2f07dbe6501b6'
TREE=ast.parse(SOURCE.read_text())
NS={'hashlib':hashlib,'json':json,'math':math,'os':os,'PurePosixPath':PurePosixPath,'re':re,'stat':stat}
exec(compile(ast.Module(body=[n for n in TREE.body if isinstance(n,(ast.FunctionDef,ast.ClassDef,ast.Assign))],type_ignores=[]),'<independently-reviewed-source>','exec'),NS)
# Reuse only the author's in-memory syscall model. Test sequences and assertions
# below are independent; production _OS is exercised only behind our own guard.
M=runpy.run_path(str(AUTHOR/'test_artifact_observer_v2.py'))


def catalog(files,roots):
    return NS['canonical_json']({'schema':'hol_stage2_artifact_observation_catalog_v1','scope':NS['SCOPE'],'files':sorted(files),'roots':sorted(roots)})


class NoIO:
    def __init__(self):self.calls=[]
    def __getattr__(self,name):
        def reject(*args,**kwargs):
            self.calls.append((name,args,kwargs));raise AssertionError('unexpected IO')
        return reject


class Guard:
    """Each relative syscall must carry a tracked directory FD and one name."""
    def __init__(self,root):
        self.root=root;self.real=NS['_OS']();self.fds={};self.calls=[];self.before=None;self.close_fault=None
    def permit(self,path,ancestor=False):
        assert path==self.root or path.startswith(self.root+'/')or ancestor and path in('/','/tmp'),path
    def component(self,name,fd):
        assert fd in self.fds and type(name)is str and name not in('','.','..')and '/'not in name
        assert stat.S_ISDIR(self.real.fstat(fd).st_mode)
        path=str(PurePosixPath(self.fds[fd])/name);self.permit(path,True);return path
    def event(self,operation,path,fd=None):
        self.calls.append((operation,path))
        if self.before:self.before(operation,path,fd)
    def lstat(self,name,*,dir_fd):
        path=self.component(name,dir_fd);self.event('lstat',path,dir_fd)
        return self.real.lstat(name,dir_fd=dir_fd)
    def readlink(self,name,*,dir_fd):
        path=self.component(name,dir_fd);self.event('readlink',path,dir_fd)
        return self.real.readlink(name,dir_fd=dir_fd)
    def open(self,name,flags,dir_fd=None):
        assert flags&3==os.O_RDONLY
        assert flags&(os.O_NONBLOCK|os.O_NOFOLLOW|os.O_CLOEXEC)==os.O_NONBLOCK|os.O_NOFOLLOW|os.O_CLOEXEC
        if dir_fd is None:assert name=='/';path='/'
        else:path=self.component(name,dir_fd)
        if path in('/','/tmp'):assert flags&os.O_DIRECTORY
        self.event('open',path,dir_fd)
        fd=self.real.open(name,flags,dir_fd=dir_fd);self.fds[fd]=path;return fd
    def fstat(self,fd):
        assert fd in self.fds;self.event('fstat',self.fds[fd],fd);return self.real.fstat(fd)
    def read(self,fd,size):
        assert fd in self.fds;path=self.fds[fd];self.permit(path);self.event('read',path,fd)
        return self.real.read(fd,size)
    def listdir(self,fd):
        assert fd in self.fds;path=self.fds[fd];self.permit(path);self.event('listdir',path,fd)
        return self.real.listdir(fd)
    def close(self,fd):
        assert fd in self.fds;path=self.fds[fd]
        fault=self.close_fault and self.close_fault(path,[p for key,p in self.fds.items()if key!=fd])
        self.event('close',path,fd);self.real.close(fd);del self.fds[fd]
        if fault:self.close_fault=None;raise OSError(errno.EINTR,'owned fixture close succeeded before injected error')


class PureReview(unittest.TestCase):
    def test_source_conservation_and_closed_cli(self):
        prior=ast.parse((C/'hol_stage2_artifact_observer_v1.py').read_text())
        def dump(n):return ast.dump(n,include_attributes=False)
        def defs(t):return {n.name:n for n in t.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
        old,new=defs(prior),defs(TREE)
        self.assertEqual(set(old),set(new))
        self.assertEqual(sorted(k for k in old if dump(old[k])!=dump(new[k])),['_Capture','_OS','path_text'])
        self.assertEqual([dump(n)for n in prior.body if isinstance(n,(ast.Assign,ast.Import,ast.ImportFrom))],[dump(n)for n in TREE.body if isinstance(n,(ast.Assign,ast.Import,ast.ImportFrom))])
        self.assertEqual([dump(n)for n in old['_OS'].body[1:]],[dump(n)for n in new['_OS'].body[1:]])
        om,nm=defs(old['_Capture']),defs(new['_Capture'])
        self.assertEqual(sorted(k for k in om if dump(om[k])!=dump(nm[k])),['bind','open_canonical','raw_identity','resolve'])
        self.assertEqual(sorted(set(nm)-set(om)),['entry_identity','record_identity'])
        self.assertEqual(len(new['activate'].body),1);self.assertIsInstance(new['activate'].body[0],ast.Raise)
        for method in('raw_identity','open_canonical'):
            text=ast.unparse(nm[method])
            self.assertIn('previous = parent\n            parent = child\n            self.ops.close(previous)',text)

    def test_noncanonical_and_forbidden_catalog_paths_before_io(self):
        for path in('//proc','//sys','//dev','///proc','/proc','/proc/x','/sys/x','/dev/x','/tmp/../proc','/tmp//x','/tmp/./x','/tmp/x\x00','/tmp/\n'):
            with self.subTest(path=path):
                ops=NoIO()
                with self.assertRaises(ValueError):NS['_observe_with_ops'](catalog([path+'/leaf'],[path]),ops)
                self.assertFalse(ops.calls)

    def test_entry_rejects_unanchored_names_before_io(self):
        for name in('','/','/tmp','..','.','a/b',None,1):
            with self.subTest(name=name):
                ops=NoIO()
                with self.assertRaises(ValueError):NS['_Capture'](ops).entry_identity(999,name)
                self.assertFalse(ops.calls)

    def test_forbidden_alias_chain_never_requests_target_metadata(self):
        for target in('/proc/item','//sys/item','../dev/item','/proc/../sample/a'):
            with self.subTest(target=target):
                fs=M['FakeFS']();fs.symlink('/sample/middle',target);fs.nodes['/sample/link']['target']='middle'
                with self.assertRaises(ValueError):NS['_Capture'](fs).bind('/sample/link')
                self.assertFalse(fs.fds)
                for operation,path,*args in fs.audit:
                    if operation in('lstat','readlink'):
                        self.assertFalse(any(path==p or path.startswith(p+'/')for p in('/proc','/sys','/dev')))

    def test_lexical_alias_parent_maps_and_directory_root_refusal(self):
        fs=M['FakeFS']();fs.symlink('/elsewhere','/sample');capture=NS['_Capture'](fs)
        canonical,row=capture.bind('/elsewhere/sub/b');capture.complete_paths()
        self.assertEqual(canonical,'/sample/sub/b');self.assertEqual(row['kind'],'regular')
        for path in('/elsewhere','/elsewhere/sub','/sample','/sample/sub','/sample/sub/b','/'):
            self.assertIn(path,capture.paths)
        self.assertEqual(capture.paths['/elsewhere']['link_target'],'/sample')
        self.assertFalse(fs.fds)
        with self.assertRaisesRegex(ValueError,'directory alias'):NS['_observe_with_ops'](catalog(['/elsewhere/a'],['/elsewhere']),fs)
        self.assertFalse(fs.fds)

    def test_malformed_root_identity_stops_before_child_access(self):
        fs=M['FakeFS']();fs.nodes['/']['nlink']=True
        with self.assertRaisesRegex(ValueError,'stat integer'):NS['_Capture'](fs).raw_identity('/sample/a')
        self.assertFalse(fs.fds)
        self.assertFalse(any(op=='lstat'for op,*args in fs.audit))


class OwnedReview(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory(prefix='independent-observer-v2-',dir='/tmp')
        self.base=Path(self.temp.name);self.root=str(self.base)
        (self.base/'sub').mkdir();(self.base/'trap').mkdir()
        (self.base/'sub/a').write_bytes(b'owned-original');(self.base/'trap/a').write_bytes(b'owned-trap')
        (self.base/'empty').write_bytes(b'');(self.base/'link').symlink_to('sub/a')
        self.ops=Guard(self.root)
    def tearDown(self):
        self.ops.before=None;self.ops.close_fault=None
        for fd in list(self.ops.fds):self.ops.close(fd)
        self.temp.cleanup()
    def observe(self):return NS['_observe_with_ops'](catalog([str(self.base/p)for p in('empty','link','sub/a')],[self.root]),self.ops)
    def test_supported_real_output_and_zero_length_hash(self):
        document=self.observe();self.assertEqual(document['before'],document['after'])
        self.assertEqual(document['before']['files'][str(self.base/'empty')],hashlib.sha256(b'').hexdigest())
        self.assertEqual(document['before']['paths'][str(self.base/'link')]['canonical_path'],str(self.base/'sub/a'))
        self.assertEqual(set(document['before']['trees'][self.root]),{'empty','link','sub','sub/a','trap','trap/a'})
        import sys
        sys.path.insert(0,str(C));import hol_stage2_linux_binding_v1 as binder
        artifacts={str(i):{'path':p,'sha256':h}for i,(p,h)in enumerate(document['before']['files'].items())}
        self.assertEqual(binder.validate_observations(document,artifacts),document['before'])
        self.assertFalse(self.ops.fds)
    def test_ancestor_swap_before_open_never_follows_new_alias(self):
        def change(operation,path,fd):
            if operation=='open'and path==str(self.base/'sub'):
                self.ops.before=None;(self.base/'sub').rename(self.base/'old-sub');(self.base/'sub').symlink_to('trap',target_is_directory=True)
        self.ops.before=change
        with self.assertRaises((ValueError,OSError)):NS['_Capture'](self.ops).raw_identity(str(self.base/'sub/a'))
        self.assertFalse(self.ops.fds)
        self.assertFalse(any(op=='read'or op=='lstat'and path==str(self.base/'trap/a')for op,path in self.ops.calls))
    def test_opened_parent_stays_anchored_during_lexical_alias_swap(self):
        observed=[]
        def change(operation,path,fd):
            if operation=='lstat'and path==str(self.base/'sub/a'):
                self.ops.before=None;(self.base/'sub').rename(self.base/'old-sub');(self.base/'sub').symlink_to('trap',target_is_directory=True)
                observed.append(self.ops.real.lstat('a',dir_fd=fd).st_ino)
        expected=(self.base/'sub/a').stat().st_ino;self.ops.before=change
        with self.assertRaises(ValueError):NS['_Capture'](self.ops).bind(str(self.base/'sub/a'))
        self.assertEqual(observed,[expected]);self.assertFalse(self.ops.fds)
        self.assertFalse(any(op=='read'for op,path in self.ops.calls))
    def test_raw_walk_close_fault_closes_new_directory(self):
        self.ops.close_fault=lambda path,others:path==self.root and str(self.base/'sub')in others
        with self.assertRaises(OSError):NS['_Capture'](self.ops).raw_identity(str(self.base/'sub/a'))
        self.assertFalse(self.ops.fds)
    def test_byte_walk_close_fault_closes_new_regular_file(self):
        self.ops.close_fault=lambda path,others:path==str(self.base/'sub')and str(self.base/'sub/a')in others
        with self.assertRaises(OSError):NS['_Capture'](self.ops).hash_file(str(self.base/'sub/a'))
        self.assertFalse(self.ops.fds);self.assertFalse(any(op=='read'for op,path in self.ops.calls))
    def test_symlink_text_swap_is_detected_under_parent_fd(self):
        readlinks=[]
        def change(operation,path,fd):
            if operation=='readlink'and path==str(self.base/'link'):
                self.ops.before=None;readlinks.append(path);(self.base/'link').unlink();(self.base/'link').symlink_to('trap/a')
        self.ops.before=change
        with self.assertRaisesRegex(ValueError,'changed around'):NS['_Capture'](self.ops).bind(str(self.base/'link'))
        self.assertEqual(readlinks,[str(self.base/'link')]);self.assertFalse(self.ops.fds)
    def test_read_exception_closes_all_descriptors(self):
        def fail(operation,path,fd):
            if operation=='read':raise OSError('owned-fixture injected read failure')
        self.ops.before=fail
        with self.assertRaisesRegex(OSError,'injected read'):self.observe()
        self.assertFalse(self.ops.fds)
    def test_late_membership_change_retains_complete_refusal(self):
        def add(operation,path,fd):
            if operation=='read':self.ops.before=None;(self.base/'late').write_bytes(b'owned-late')
        self.ops.before=add
        with self.assertRaisesRegex(ValueError,'membership'):self.observe()
        self.assertFalse(self.ops.fds)


if __name__=='__main__':unittest.main()
