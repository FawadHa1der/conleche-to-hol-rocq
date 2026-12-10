"""Actual _OS methods on exclusively owned disposable synthetic files.

Root authorized this production-adapter fixture boundary. No proof/toolchain,
process, resource, native-map or lock path can pass the syscall guard. Only '/'
and '/tmp' ancestor identity/descriptor checks are allowed outside the fixture;
enumeration and byte reads remain inside it. The CLI is never invoked.
"""
import ast
import errno
import hashlib
import json
import math
import os
from pathlib import Path,PurePosixPath
import re
import stat
import tempfile
import unittest

HERE=Path(__file__).resolve().parent
CLOUD=HERE.parents[1]
SOURCE=CLOUD/'hol_stage2_artifact_observer_v2.py'
N={'hashlib':hashlib,'json':json,'math':math,'os':os,'PurePosixPath':PurePosixPath,'re':re,'stat':stat}
tree=ast.parse(SOURCE.read_text())
body=[node for node in tree.body if isinstance(node,(ast.FunctionDef,ast.Assign,ast.ClassDef))]
exec(compile(ast.Module(body=body,type_ignores=[]),'<owned-fictional-production-adapter-source>','exec'),N)


class Guard:
    def __init__(self,root):
        self.root=root;self.real=N['_OS']();self.fds={};self.calls=[];self.denied=[];self.after_readlink=None

    def permitted(self,path,ancestors=False):
        inside=path==self.root or path.startswith(self.root+'/')
        if not inside and not(ancestors and path in('/','/tmp')):
            self.denied.append(path);raise ValueError('fixture guard refused external identity before syscall')
        return path

    def component(self,path,dir_fd):
        assert dir_fd in self.fds and '/'not in path and path not in('.','..')
        return str(PurePosixPath(self.fds[dir_fd])/path)

    def lstat(self,path,dir_fd=None):
        full=self.component(path,dir_fd)
        self.permitted(full,True);self.calls.append(('lstat',full));return self.real.lstat(path,dir_fd=dir_fd)

    def readlink(self,path,dir_fd=None):
        full=self.component(path,dir_fd)
        self.permitted(full);self.calls.append(('readlink',full));target=self.real.readlink(path,dir_fd=dir_fd)
        path=full
        if self.after_readlink:self.after_readlink(path)
        return target

    def open(self,path,flags,dir_fd=None):
        required=os.O_RDONLY|os.O_NONBLOCK|os.O_NOFOLLOW|os.O_CLOEXEC
        assert flags&required==required and flags&3==0
        if dir_fd is None:assert path=='/';full='/'
        else:
            assert dir_fd in self.fds and '/'not in path and path not in('.','..')
            full=str(PurePosixPath(self.fds[dir_fd])/path)
        self.permitted(full,True)
        if full in('/','/tmp'):assert flags&os.O_DIRECTORY
        self.calls.append(('open',full));fd=self.real.open(path,flags,dir_fd=dir_fd);self.fds[fd]=full;return fd

    def fstat(self,fd):
        assert fd in self.fds;self.calls.append(('fstat',self.fds[fd]));return self.real.fstat(fd)

    def listdir(self,fd):
        self.permitted(self.fds[fd]);self.calls.append(('listdir',self.fds[fd]));return self.real.listdir(fd)

    def read(self,fd,size):
        self.permitted(self.fds[fd]);self.calls.append(('read',self.fds[fd]));return self.real.read(fd,size)

    def close(self,fd):
        assert fd in self.fds;self.calls.append(('close',self.fds[fd]));self.real.close(fd);del self.fds[fd]


class OwnedFilesystemAdapter(unittest.TestCase):
    def setUp(self):
        self.temporary=tempfile.TemporaryDirectory(prefix='hol-stage2-observer-fiction-',dir='/tmp')
        self.root=self.temporary.name;self.base=Path(self.root)
        (self.base/'sub').mkdir();(self.base/'a').write_bytes(b'fictional-a')
        (self.base/'sub/b').write_bytes(b'fictional-b');(self.base/'link').symlink_to('a')
        self.guard=Guard(self.root)

    def tearDown(self):
        for fd in list(self.guard.fds):self.guard.close(fd)
        self.temporary.cleanup()

    def catalog(self):
        return N['canonical_json']({'schema':'hol_stage2_artifact_observation_catalog_v1','scope':N['SCOPE'],
            'files':sorted(str(self.base/name)for name in('a','link','sub/b')),'roots':[self.root]})

    def observe(self):return N['_observe_with_ops'](self.catalog(),self.guard)

    def test_real_adapter_document_and_guard_scope(self):
        result=self.observe();self.assertEqual(result['before'],result['after'])
        self.assertEqual(result['before']['files'][str(self.base/'a')],hashlib.sha256(b'fictional-a').hexdigest())
        self.assertEqual(result['before']['paths'][str(self.base/'link')]['link_target'],'a')
        self.assertFalse(self.guard.fds);self.assertFalse(self.guard.denied)
        for operation,path in self.guard.calls:
            if operation in('read','listdir'):self.assertTrue(path==self.root or path.startswith(self.root+'/'))
            else:self.assertTrue(path in('/','/tmp')or path==self.root or path.startswith(self.root+'/'))

    def test_real_hardlink_refusal_without_file_bytes(self):
        os.link(self.base/'a',self.base/'second-link')
        with self.assertRaisesRegex(ValueError,'hardlinked'):self.observe()
        self.assertFalse(any(op=='read'for op,path in self.guard.calls));self.assertFalse(self.guard.fds)

    def test_real_fifo_refusal_without_open_or_read(self):
        os.mkfifo(self.base/'fifo')
        with self.assertRaisesRegex(ValueError,'special artifact'):self.observe()
        self.assertFalse(any(op=='read'or op=='open'and path==str(self.base/'fifo')for op,path in self.guard.calls))
        self.assertFalse(self.guard.fds)

    def test_real_readlink_change_is_detected(self):
        def swap(path):
            self.guard.after_readlink=None
            os.unlink(path);os.symlink('sub/b',path)
        self.guard.after_readlink=swap
        with self.assertRaisesRegex(ValueError,'changed around lstat/readlink'):self.observe()
        self.assertFalse(self.guard.fds)

    def test_real_no_follow_and_directory_flags(self):
        capture=N['_Capture'](self.guard);fd=capture.open_canonical(self.root,directory=True)
        flags=os.O_RDONLY|os.O_NONBLOCK|os.O_NOFOLLOW|os.O_CLOEXEC
        try:
            with self.assertRaises(OSError)as link_error:self.guard.open('link',flags,dir_fd=fd)
            self.assertEqual(link_error.exception.errno,errno.ELOOP)
            with self.assertRaises(OSError)as directory_error:self.guard.open('a',flags|os.O_DIRECTORY,dir_fd=fd)
            self.assertEqual(directory_error.exception.errno,errno.ENOTDIR)
        finally:self.guard.close(fd)
        self.assertFalse(self.guard.fds)

    def test_external_symlink_target_refused_before_real_syscall(self):
        (self.base/'link').unlink();(self.base/'link').symlink_to('/outside-fiction-refused')
        with self.assertRaisesRegex(ValueError,'fixture guard refused external'):self.observe()
        self.assertIn('/outside-fiction-refused',self.guard.denied)
        self.assertFalse(any(path=='/outside-fiction-refused'for op,path in self.guard.calls))
        self.assertFalse(self.guard.fds)

    def test_nested_real_directory_alias_refused(self):
        (self.base/'directory-alias').symlink_to('sub',target_is_directory=True)
        with self.assertRaisesRegex(ValueError,'recursive directory aliases'):self.observe()
        self.assertFalse(self.guard.fds)

if __name__=='__main__':unittest.main()
