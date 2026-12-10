"""In-memory filesystem fixtures only. No operational module import or syscall."""
import ast
import copy
import hashlib
import json
import math
from pathlib import Path,PurePosixPath
import re
import stat
from types import SimpleNamespace
import unittest

HERE=Path(__file__).resolve().parent
CLOUD=HERE.parents[1]
SOURCE=CLOUD/'hol_stage2_artifact_observer_v2.py'
FLAGS=SimpleNamespace(O_RDONLY=0,O_NONBLOCK=2048,O_NOFOLLOW=131072,O_CLOEXEC=524288,O_DIRECTORY=65536)
N={'hashlib':hashlib,'json':json,'math':math,'PurePosixPath':PurePosixPath,'re':re,'stat':stat,'os':FLAGS}
tree=ast.parse(SOURCE.read_text())
body=[node for node in tree.body if isinstance(node,(ast.FunctionDef,ast.Assign))or isinstance(node,ast.ClassDef)and node.name=='_Capture']
exec(compile(ast.Module(body=body,type_ignores=[]),'<fictional-artifact-observer-source>','exec'),N)

def encoded(value):return (json.dumps(value,sort_keys=True,separators=(',',':'))+'\n').encode()

class FakeFS:
    def __init__(self):
        self.nodes={};self.fds={};self.nextfd=10;self.nextino=1;self.audit=[];self.hook=None
        self.directory('/');self.directory('/sample');self.directory('/sample/sub')
        self.file('/sample/a',b'abc');self.file('/sample/sub/b',b'data');self.symlink('/sample/link','a')

    def add(self,path,kind,data=b'',target=None):
        self.nodes[path]={'kind':kind,'data':data,'target':target,'ino':self.nextino,'nlink':2 if kind==stat.S_IFDIR else 1,'time':1}
        self.nextino+=1

    def directory(self,path):self.add(path,stat.S_IFDIR)
    def file(self,path,data):self.add(path,stat.S_IFREG,data)
    def symlink(self,path,target):self.add(path,stat.S_IFLNK,target=target)

    def event(self,operation,*args):
        self.audit.append((operation,*args))
        if self.hook:self.hook(self,operation,*args)

    def canonical(self,path,follow_leaf=True):
        pending=list(PurePosixPath(path).parts[1:]);resolved=[];count=0
        while pending:
            part=pending.pop(0)
            if part in('','.'):continue
            if part=='..':resolved.pop();continue
            current='/'+ '/'.join(resolved+[part]);node=self.nodes[current]
            if node['kind']==stat.S_IFLNK and (pending or follow_leaf):
                count+=1
                if count>50:raise ValueError('fictional symlink loop')
                target=node['target']
                if target.startswith('/'):resolved=[]
                pending=target.split('/')+pending
            else:resolved.append(part)
        return '/'+ '/'.join(resolved)

    def stat(self,node):
        return SimpleNamespace(st_dev=1,st_ino=node['ino'],st_mode=node['kind']|0o555,st_nlink=node['nlink'],
            st_size=len(node['target'].encode())if node['kind']==stat.S_IFLNK else len(node['data']),st_mtime_ns=node['time'],st_ctime_ns=node['time'])

    def component(self,path,dir_fd):
        assert dir_fd in self.fds and '/'not in path and path not in('.','..')
        assert self.fds[dir_fd]['node']['kind']==stat.S_IFDIR
        return str(PurePosixPath(self.fds[dir_fd]['path'])/path)

    def lstat(self,path,dir_fd=None):
        full=self.component(path,dir_fd)
        self.event('lstat',full);return self.stat(self.nodes[full])

    def readlink(self,path,dir_fd=None):
        full=self.component(path,dir_fd)
        self.event('readlink',full);return self.nodes[full]['target']

    def open(self,path,flags,dir_fd=None):
        self.event('open',path,flags,dir_fd)
        assert flags&(FLAGS.O_NONBLOCK|FLAGS.O_NOFOLLOW|FLAGS.O_CLOEXEC)==FLAGS.O_NONBLOCK|FLAGS.O_NOFOLLOW|FLAGS.O_CLOEXEC
        assert flags&3==0
        if dir_fd is None:assert path=='/';full='/'
        else:
            assert '/'not in path and self.fds[dir_fd]['node']['kind']==stat.S_IFDIR
            full=str(PurePosixPath(self.fds[dir_fd]['path'])/path)
        node=self.nodes[full]
        if node['kind']==stat.S_IFLNK:raise OSError('fake O_NOFOLLOW refusal')
        if flags&FLAGS.O_DIRECTORY and node['kind']!=stat.S_IFDIR:raise OSError('fake O_DIRECTORY refusal')
        fd=self.nextfd;self.nextfd+=1;self.fds[fd]={'path':full,'node':node,'position':0};return fd

    def fstat(self,fd):
        self.event('fstat',fd);return self.stat(self.fds[fd]['node'])

    def read(self,fd,size):
        self.event('read',fd,size);row=self.fds[fd]
        assert row['node']['kind']==stat.S_IFREG
        data=row['node']['data'][row['position']:row['position']+size];row['position']+=len(data);return data

    def listdir(self,fd):
        self.event('listdir',fd);path=self.fds[fd]['path']
        return sorted(PurePosixPath(name).name for name in self.nodes if name!=path and str(PurePosixPath(name).parent)==path)

    def close(self,fd):
        self.event('close',fd);del self.fds[fd]


def catalog(files=None,roots=None):
    return encoded({'schema':'hol_stage2_artifact_observation_catalog_v1','scope':N['SCOPE'],
        'files':files if files is not None else ['/sample/a','/sample/link','/sample/sub/b'],
        'roots':roots if roots is not None else ['/sample']})


class ArtifactObserverSource(unittest.TestCase):
    def setUp(self):self.fs=FakeFS()

    def observe(self,raw=None):return N['_observe_with_ops'](catalog()if raw is None else raw,self.fs)

    def test_complete_fictional_document_and_closed_descriptors(self):
        result=self.observe();self.assertEqual(result['before'],result['after'])
        self.assertEqual(set(result),{'schema','before','after','scope','observer_receipt_member'})
        self.assertEqual(result['before']['files']['/sample/a'],hashlib.sha256(b'abc').hexdigest())
        self.assertEqual(result['before']['paths']['/sample/link']['canonical_path'],'/sample/a')
        self.assertEqual(set(result['before']['trees']['/sample']),{'a','link','sub','sub/b'})
        self.assertFalse(self.fs.fds)

    def test_frozen_binder_accepts_supported_fictional_shape_only(self):
        import sys
        sys.path.insert(0,str(CLOUD));import hol_stage2_linux_binding_v1 as binder
        result=self.observe();artifacts={str(i):{'path':path,'sha256':pin}for i,(path,pin)in enumerate(result['before']['files'].items())}
        self.assertEqual(binder.validate_observations(result,artifacts),result['before'])

    def test_cli_activation_closed_before_io(self):
        with self.assertRaisesRegex(RuntimeError,'source-only'):N['activate']()
        self.assertFalse(self.fs.audit)
        self.assertNotIn('_OS',N)

    def test_declared_catalog_order_and_scope(self):
        for raw in (catalog(['/sample/link','/sample/a']),catalog(['/sample/a','/sample/a']),catalog(['/outside/a']),
                    catalog(['/sample/a'],['/']),catalog(['/proc/f'],['/proc']),b'{"schema":0,"schema":1}',b'1e400'):
            with self.subTest(raw=raw),self.assertRaises(ValueError):self.observe(raw)
        self.assertFalse(self.fs.audit)

    def test_hardlink_and_special_refuse_before_byte_open(self):
        for kind in ('hardlink','fifo'):
            self.fs=FakeFS()
            if kind=='hardlink':self.fs.nodes['/sample/a']['nlink']=2
            else:self.fs.nodes['/sample/a']['kind']=stat.S_IFIFO
            with self.subTest(kind=kind),self.assertRaises(ValueError):self.observe()
            self.assertFalse(any(event[0]=='read'for event in self.fs.audit));self.assertFalse(self.fs.fds)

    def test_directory_alias_compatibility_refusal_preserved(self):
        self.fs.symlink('/alias','/sample')
        with self.assertRaisesRegex(ValueError,'inventory root is a directory alias'):
            self.observe(catalog(['/alias/a'],['/alias']))
        # Broadening to '/' is prohibited rather than pretending frozen265 can
        # cover a direct child of a directory alias through an unbounded walk.
        with self.assertRaisesRegex(ValueError,'filesystem-root'):
            self.observe(catalog(['/alias/a'],['/']))
        self.assertFalse(self.fs.fds)

    def test_nested_directory_alias_and_loop_refuse(self):
        for kind in ('directory','loop'):
            self.fs=FakeFS();self.fs.nodes['/sample/link']['target']='sub'if kind=='directory'else'link'
            with self.subTest(kind=kind),self.assertRaises(ValueError):self.observe()
            self.assertFalse(self.fs.fds)

    def test_unselected_regular_member_observed_but_not_byte_opened(self):
        self.fs.file('/sample/unselected',b'not-a-requested-byte-input')
        result=self.observe()
        self.assertIn('unselected',result['before']['trees']['/sample'])
        self.assertNotIn('/sample/unselected',result['before']['files'])
        self.assertFalse(any(event[:2]==('open','unselected')for event in self.fs.audit))

    def test_missing_unrepresentable_and_oversize_members_refuse(self):
        for name in ('bad name','x'*256):
            self.fs=FakeFS();self.fs.file('/sample/'+name,b'x')
            with self.subTest(name=name[:20]),self.assertRaisesRegex(ValueError,'membership entry'):self.observe()
            self.assertFalse(self.fs.fds)
        self.fs=FakeFS()
        with self.assertRaises(KeyError):self.observe(catalog(['/sample/missing']))

    def test_stream_failure_closes_every_descriptor(self):
        def fail(fs,op,*args):
            if op=='read':raise OSError('fictional I/O failure')
        self.fs.hook=fail
        with self.assertRaisesRegex(OSError,'fictional I/O'):self.observe()
        self.assertFalse(self.fs.fds)

    def test_swapped_open_inode_refuses_before_byte_access(self):
        def swap(fs,op,*args):
            if op=='fstat'and fs.fds[args[0]]['path']=='/sample/a':
                fs.fds[args[0]]['node']=copy.deepcopy(fs.fds[args[0]]['node']);fs.fds[args[0]]['node']['ino']=999
                fs.hook=None
        self.fs.hook=swap
        with self.assertRaisesRegex(ValueError,'descriptor differs'):self.observe()
        self.assertFalse(any(event[0]=='read'for event in self.fs.audit));self.assertFalse(self.fs.fds)

    def test_byte_growth_and_short_read_refuse(self):
        for data in (b'ab',b'abcd'):
            self.fs=FakeFS()
            def change(fs,op,*args):
                if op=='read':fs.fds[args[0]]['node']['data']=data;fs.hook=None
            self.fs.hook=change
            with self.subTest(data=data),self.assertRaises(ValueError):self.observe()
            self.assertFalse(self.fs.fds)

    def test_same_size_content_change_between_passes_refuses(self):
        count=0
        def change(fs,op,*args):
            nonlocal count
            if op=='listdir'and fs.fds[args[0]]['path']=='/sample':
                count+=1
                if count==3:fs.nodes['/sample/a']['data']=b'xyz'
        self.fs.hook=change
        with self.assertRaisesRegex(ValueError,'across complete passes'):self.observe()
        self.assertFalse(self.fs.fds)

    def test_terminal_membership_detects_late_file_without_directory_time(self):
        reads=0
        def change(fs,op,*args):
            nonlocal reads
            if op=='read':
                reads+=1
                if reads==1:fs.file('/sample/late',b'late')
        self.fs.hook=change
        with self.assertRaisesRegex(ValueError,'terminal recursive membership'):self.observe()
        self.assertFalse(self.fs.fds)

    def test_metadata_change_across_read_refuses(self):
        def change(fs,op,*args):
            if op=='read':fs.fds[args[0]]['node']['time']+=1;fs.hook=None
        self.fs.hook=change
        with self.assertRaisesRegex(ValueError,'identity changed across byte read'):self.observe()
        self.assertFalse(self.fs.fds)

    def test_caps_and_integer_stat_types(self):
        for key,value in (('MAX_PATHS',1),('MAX_ENTRIES',1),('MAX_FILE_BYTES',1),('MAX_TOTAL_READ_BYTES',1),('MAX_PATH_TEXT_BYTES',1)):
            self.fs=FakeFS();old=N[key];N[key]=value
            try:
                with self.subTest(key=key),self.assertRaises(ValueError):self.observe()
            finally:N[key]=old
            self.assertFalse(self.fs.fds)
        self.fs=FakeFS();self.fs.nodes['/sample/a']['nlink']=True
        with self.assertRaisesRegex(ValueError,'stat integer'):self.observe()

    def test_no_imported_operational_module_or_production_entry_in_fixture(self):
        self.assertNotIn('_OS',N)
        source=ast.parse(SOURCE.read_text())
        imports={alias.name for node in source.body if isinstance(node,ast.Import)for alias in node.names}
        self.assertEqual(imports,{'hashlib','json','math','os','re','stat'})
        self.assertNotIn('subprocess',imports);self.assertNotIn('resource',imports)
        self.assertFalse(any(event[0]not in {'lstat','readlink','open','fstat','read','listdir','close'}for event in self.fs.audit))

if __name__=='__main__':unittest.main()
