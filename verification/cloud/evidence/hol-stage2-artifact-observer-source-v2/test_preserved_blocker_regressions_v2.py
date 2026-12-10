"""Author regression adaptation of preserved independent V1 SOURCE review: only memory and exclusively owned /tmp fixtures.

The observer's top-level CLI and _production_bytes are never called. Forbidden
target tests run only in the in-memory model; no real external symlink is made.
"""
import ast
import copy
import errno
import hashlib
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import stat
import tempfile
from types import SimpleNamespace
import unittest

HERE=Path(__file__).resolve().parent
CLOUD=HERE.parents[1]
SOURCE=CLOUD/'hol_stage2_artifact_observer_v2.py'
N={'hashlib':hashlib,'json':json,'math':math,'os':os,'PurePosixPath':PurePosixPath,'re':re,'stat':stat}
tree=ast.parse(SOURCE.read_text())
body=[node for node in tree.body if isinstance(node,(ast.FunctionDef,ast.Assign,ast.ClassDef))]
exec(compile(ast.Module(body=body,type_ignores=[]),'<independent-observer-source>','exec'),N)
FLAGS=SimpleNamespace(**{name:getattr(os,name)for name in ('O_RDONLY','O_NONBLOCK','O_NOFOLLOW','O_CLOEXEC','O_DIRECTORY')})
fixture_tree=ast.parse((HERE/'test_artifact_observer_v2.py').read_text())
fixture_nodes=[node for node in fixture_tree.body if isinstance(node,ast.ClassDef)and node.name=='FakeFS']
F={'PurePosixPath':PurePosixPath,'SimpleNamespace':SimpleNamespace,'stat':stat,'FLAGS':FLAGS}
exec(compile(ast.Module(body=fixture_nodes,type_ignores=[]),'<source-only-in-memory-filesystem>','exec'),F)
FakeFS=F['FakeFS']


def catalog(files,roots):
    return N['canonical_json']({'schema':'hol_stage2_artifact_observation_catalog_v1','scope':N['SCOPE'],
                                'files':sorted(files),'roots':sorted(roots)})


class OwnedGuard:
    def __init__(self,root):
        self.root=root;self.os=N['_OS']();self.fds={};self.calls=[];self.before_open=None;self.after_read=None;self.close_failure=False

    def allow(self,path,ancestor=False):
        if not(path==self.root or path.startswith(self.root+'/') or ancestor and path in('/','/tmp')):
            raise ValueError('owned-fixture guard rejects external syscall')
        return path

    def component(self,path,dir_fd):
        assert dir_fd in self.fds and '/'not in path and path not in('.','..')
        return str(PurePosixPath(self.fds[dir_fd])/path)

    def lstat(self,path,dir_fd=None):
        full=self.component(path,dir_fd)
        self.allow(full,True);self.calls.append(('lstat',full));return self.os.lstat(path,dir_fd=dir_fd)

    def readlink(self,path,dir_fd=None):
        full=self.component(path,dir_fd)
        self.allow(full);self.calls.append(('readlink',full));return self.os.readlink(path,dir_fd=dir_fd)

    def open(self,path,flags,dir_fd=None):
        required=os.O_NONBLOCK|os.O_NOFOLLOW|os.O_CLOEXEC
        assert flags&required==required and flags&3==os.O_RDONLY
        if dir_fd is None:
            assert path=='/';full='/'
        else:
            assert dir_fd in self.fds and '/'not in path and path not in('.','..')
            full=str(PurePosixPath(self.fds[dir_fd])/path)
        self.allow(full,True)
        if full in('/','/tmp'):assert flags&os.O_DIRECTORY
        if self.before_open:self.before_open(full,flags)
        self.calls.append(('open',full));fd=self.os.open(path,flags,dir_fd=dir_fd);self.fds[fd]=full;return fd

    def fstat(self,fd):
        assert fd in self.fds;self.calls.append(('fstat',self.fds[fd]));return self.os.fstat(fd)

    def listdir(self,fd):
        self.allow(self.fds[fd]);self.calls.append(('listdir',self.fds[fd]));return self.os.listdir(fd)

    def read(self,fd,size):
        self.allow(self.fds[fd]);self.calls.append(('read',self.fds[fd]));result=self.os.read(fd,size)
        if self.after_read:self.after_read(self.fds[fd])
        return result

    def close(self,fd):
        assert fd in self.fds
        path=self.fds[fd]
        failure=self.close_failure and path==self.root and any(p.startswith(self.root+'/')for key,p in self.fds.items()if key!=fd)
        self.calls.append(('close',path));self.os.close(fd);del self.fds[fd]
        if failure:
            self.close_failure=False
            raise OSError(errno.EINTR,'fictional close completed, then reported interruption')


class MemoryReview(unittest.TestCase):
    def test_cli_remains_unconditional_refusal(self):
        activate=next(node for node in tree.body if isinstance(node,ast.FunctionDef)and node.name=='activate')
        self.assertEqual(len(activate.body),1);self.assertIsInstance(activate.body[0],ast.Raise)

    def test_forbidden_ancestor_alias_must_refuse_before_target_metadata(self):
        fs=FakeFS();fs.directory('/proc');fs.file('/proc/fictional-entry',b'never real resource bytes')
        fs.symlink('/sample/alias','/proc')
        touched=[]
        original=fs.lstat
        def guarded_lstat(path,dir_fd=None):
            actual=fs.component(path,dir_fd)
            if actual=='/proc' or actual.startswith('/proc/'):
                touched.append((path,actual))
                raise ValueError('fake forbidden target would receive metadata access')
            return original(path,dir_fd=dir_fd)
        fs.lstat=guarded_lstat
        with self.assertRaises(ValueError):N['_Capture'](fs).bind('/sample/alias/fictional-entry')
        self.assertEqual(touched,[],'forbidden target touched through unchecked ancestor alias')
        self.assertFalse(fs.fds)

    def test_double_leading_slash_forbidden_catalog_is_refused_without_io(self):
        for root in ('//proc','//sys','//dev'):
            with self.subTest(root=root),self.assertRaises(ValueError):
                N['catalog_from_bytes'](catalog([root+'/fictional'],[root]))

    def test_caps_and_alias_chain_on_memory_only(self):
        fs=FakeFS();fs.symlink('/sample/intermediate','a');fs.nodes['/sample/link']['target']='intermediate'
        document=N['_observe_with_ops'](catalog(['/sample/link'],['/sample']),fs)
        self.assertIn('/sample/intermediate',document['before']['paths']);self.assertFalse(fs.fds)
        for key in ('MAX_PATHS','MAX_ENTRIES','MAX_PATH_TEXT_BYTES','MAX_FILE_BYTES','MAX_TOTAL_READ_BYTES'):
            old=N[key];N[key]=1
            try:
                fs=FakeFS()
                with self.subTest(cap=key),self.assertRaises(ValueError):N['_observe_with_ops'](catalog(['/sample/a'],['/sample']),fs)
                self.assertFalse(fs.fds)
            finally:N[key]=old


class OwnedFilesystemReview(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory(prefix='hol-observer-independent-fiction-',dir='/tmp')
        self.root=self.tmp.name;self.base=Path(self.root)
        (self.base/'sub').mkdir();(self.base/'a').write_bytes(b'owned-a');(self.base/'sub/b').write_bytes(b'owned-b')
        (self.base/'link').symlink_to('a')
        self.guard=OwnedGuard(self.root)

    def tearDown(self):
        self.guard.close_failure=False
        for fd in list(self.guard.fds):self.guard.close(fd)
        self.tmp.cleanup()

    def observe(self):
        return N['_observe_with_ops'](catalog([str(self.base/name)for name in('a','link','sub/b')],[self.root]),self.guard)

    def test_supported_document_matches_frozen_binder_shape(self):
        result=self.observe()
        import sys
        sys.path.insert(0,str(CLOUD))
        import hol_stage2_linux_binding_v1 as binder
        artifacts={str(i):{'path':path,'sha256':pin}for i,(path,pin)in enumerate(result['before']['files'].items())}
        self.assertEqual(binder.validate_observations(result,artifacts),result['before'])
        self.assertFalse(self.guard.fds)
        self.assertTrue(all(path==self.root or path.startswith(self.root+'/')for op,path in self.guard.calls if op in('read','listdir')))

    def test_handoff_close_error_does_not_leak_child_descriptor(self):
        self.guard.close_failure=True
        with self.assertRaises((OSError,AssertionError)):self.observe()
        self.assertFalse(self.guard.fds,'anchored child leaked when prior directory close raised')

    def test_leaf_swap_to_symlink_or_fifo_refuses_before_bytes(self):
        for kind in ('symlink','fifo'):
            with self.subTest(kind=kind):
                def swap(path,flags):
                    if path==str(self.base/'a') and not flags&os.O_DIRECTORY:
                        self.guard.before_open=None;(self.base/'a').unlink()
                        if kind=='symlink':(self.base/'a').symlink_to('sub/b')
                        else:os.mkfifo(self.base/'a')
                self.guard.before_open=swap
                with self.assertRaises((ValueError,OSError)):self.observe()
                self.assertFalse(any(op=='read'for op,path in self.guard.calls));self.assertFalse(self.guard.fds)
                (self.base/'a').unlink();(self.base/'a').write_bytes(b'owned-a');self.guard.calls=[]

    def test_directory_swap_refuses_before_wrong_descriptor_use(self):
        def swap(path,flags):
            if path==str(self.base/'sub'):
                self.guard.before_open=None;(self.base/'sub').rename(self.base/'old-sub')
                (self.base/'sub').mkdir();(self.base/'sub/b').write_bytes(b'owned-b')
        self.guard.before_open=swap
        with self.assertRaises(ValueError):self.observe()
        self.assertFalse(any(op=='read'for op,path in self.guard.calls));self.assertFalse(self.guard.fds)

    def test_late_regular_member_and_metadata_change_refuse(self):
        def add(path):
            self.guard.after_read=None;(self.base/'late').write_bytes(b'owned-late')
        self.guard.after_read=add
        with self.assertRaisesRegex(ValueError,'membership'):self.observe()
        self.assertFalse(self.guard.fds)
        (self.base/'late').unlink()
        def mutate(path):
            self.guard.after_read=None;os.chmod(path,0o400)
        self.guard.after_read=mutate
        with self.assertRaisesRegex(ValueError,'changed'):self.observe()
        self.assertFalse(self.guard.fds)


if __name__=='__main__':unittest.main()
