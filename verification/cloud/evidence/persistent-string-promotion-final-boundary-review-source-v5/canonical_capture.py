"""Finite canonical byte capture for independent V8 boundary review.

Import and construction perform no filesystem access. Operational methods read
only the explicit pinned leaves and their ancestors, write nothing, and never
read process, resource, clock, environment or archive-decoder state. This is a
separate component; no older capture source is changed.
"""
import hashlib
import os
from pathlib import PurePosixPath
import re
import stat
from types import MappingProxyType

ROOT='/workspace/conleche-to-hol-rocq'
PYTHON='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'
PYTHON_SHA='fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'
MAX_FILES=16384
MAX_FILE_BYTES=256*2**20
MAX_TOTAL_BYTES=2*2**30
CHUNK_BYTES=1024*1024
IDENTITY_KEYS=('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')
PARENT_KEYS=('mode','dev','ino','nlink')

def need(value,message):
    if not value:raise ValueError(message)

def validate_map(pins):
    need(type(pins)is dict and 0<len(pins)<=MAX_FILES,'finite explicit pin map count')
    result={}
    for path,digest in pins.items():
        need(type(path)is str and path.startswith('/') and str(PurePosixPath(path))==path
             and '\x00'not in path and '\\'not in path
             and all(part not in ('','.','..') for part in path[1:].split('/')),
             'canonical absolute lexical input path')
        need(type(digest)is str and re.fullmatch('[0-9a-f]{64}',digest)is not None,'complete SHA256 pin')
        need(path.startswith(ROOT+'/') or path.startswith('/workspace/.proof-native/')
             or path.startswith('/workspace/.proof-linux/') or (path==PYTHON and digest==PYTHON_SHA),
             'exact V8 finite input domain; no aliases')
        result[path]=digest
    return result

def identity(value):return {key:getattr(value,'st_'+key) for key in IDENTITY_KEYS}
def parent_identity(value):return {key:getattr(value,'st_'+key) for key in PARENT_KEYS}

def inspect_leaf(path):
    parents={}
    for parent in reversed(PurePosixPath(path).parents):
        name=str(parent);value=os.lstat(name)
        need(stat.S_ISDIR(value.st_mode) and os.path.realpath(name,strict=True)==name,
             'canonical real input ancestor: '+name)
        parents[name]=parent_identity(value)
    value=os.lstat(path)
    need(stat.S_ISREG(value.st_mode) and value.st_nlink==1 and os.path.realpath(path,strict=True)==path,
         'canonical single-link regular input leaf: '+path)
    need(type(value.st_size)is int and 0<=value.st_size<=MAX_FILE_BYTES,'per-leaf256MiB bound before allocation')
    return identity(value),parents

class CaptureFailure(ValueError):
    def __init__(self,error,observation):
        super().__init__(str(error));self.observation=observation

class Capture:
    def __init__(self,pins):
        self.pins=MappingProxyType(validate_map(pins))
        self.buffers={};self.identities={};self.parents={};self.total=0
        self.first_reads={};self.second_reads={};self.closures=[];self.failures=[]
        self._inventory={};self._phase='new'

    def _inventory_all(self):
        need(self._phase=='reading','inventory phase')
        total=0
        for path in sorted(self.pins):
            leaf,parents=inspect_leaf(path)
            total+=leaf['size'];need(total<=MAX_TOTAL_BYTES,'aggregate2GiB bound before allocation')
            for parent,value in parents.items():
                need(parent not in self.parents or self.parents[parent]==value,'ancestor changed during complete inventory')
                self.parents[parent]=dict(value)
            self.identities[path]=dict(leaf)
            self._inventory[path]=(dict(leaf),{p:dict(v) for p,v in parents.items()})
        self.total=total

    def _read(self,path,second):
        expected,parents=self._inventory[path]
        row={'path':path,'expected_sha256':self.pins[path],'bytes_observed':0,'observed_sha256':None,
             'before_identity':None,'opened_identity':None,'after_fd_identity':None,'after_identity':None,
             'parents_before':None,'parents_after':None,'completed':False,'error':None,'cleanup_error':None}
        target=self.second_reads if second else self.first_reads
        target[path]=row
        hashed=hashlib.sha256();chunks=[];fd=None;count=0
        try:
            before,prior_parents=inspect_leaf(path)
            row.update(before_identity=before,parents_before=prior_parents)
            need(before==expected and prior_parents==parents,'leaf or ancestor differs before complete read')
            fd=os.open(path,os.O_RDONLY|os.O_NOFOLLOW|os.O_NONBLOCK|os.O_CLOEXEC)
            opened=identity(os.fstat(fd));row['opened_identity']=opened
            need(opened==expected,'opened descriptor differs from inventory')
            if second:
                retained=self.buffers[path]
                need(type(retained)is bytes and len(retained)==expected['size'],'retained full first-read buffer shape')
            while True:
                block=os.read(fd,CHUNK_BYTES)
                need(type(block)is bytes and len(block)<=CHUNK_BYTES,'bounded bytes read contract')
                if not block:break
                old_count=count;count+=len(block);row['bytes_observed']=count
                need(count<=expected['size'],'input grew beyond original bounded size')
                hashed.update(block)
                if second:need(block==retained[old_count:count],'independent complete reread bytes differ')
                else:chunks.append(block)
            row['after_fd_identity']=identity(os.fstat(fd))
            need(count==expected['size'],'short complete input read')
            need(row['after_fd_identity']==expected,'descriptor identity changed during complete read')
            os.close(fd);fd=None
            after,after_parents=inspect_leaf(path)
            row.update(after_identity=after,parents_after=after_parents,observed_sha256=hashed.hexdigest())
            need(after==expected and after_parents==parents,'leaf or ancestor differs after complete read')
            need(row['observed_sha256']==self.pins[path],'complete input SHA256 differs')
            row['completed']=True
            return None if second else b''.join(chunks)
        except BaseException as error:
            row.update(observed_sha256=hashed.hexdigest(),error={'type':type(error).__name__,'message':str(error)})
            self.failures.append(row)
            raise CaptureFailure(error,row)from error
        finally:
            if fd is not None:
                try:os.close(fd)
                except BaseException as error:row['cleanup_error']={'type':type(error).__name__,'message':str(error)}

    def read_all(self):
        need(self._phase=='new','complete first read is single use')
        self._phase='reading'
        try:
            self._inventory_all()
            for path in sorted(self.pins):self.buffers[path]=self._read(path,False)
            self._phase='read';self.finish()
            return self.buffers
        except BaseException:
            self._phase='failed';raise

    def finish(self):
        need(self._phase in ('read','reread'),'complete successful capture phase required for closure')
        leaves={};parents={}
        record={'schema':'persistent_string_promotion_boundary_canonical_identity_closure_v1',
                'leaf_identities':leaves,'parent_identities':parents,'completed':False,'error':None}
        self.closures.append(record)
        try:
            for path in sorted(self.pins):
                leaf,observed_parents=inspect_leaf(path)
                leaves[path]=leaf
                for parent,value in observed_parents.items():
                    need(parent not in parents or parents[parent]==value,'ancestor differs within final closure')
                    parents[parent]=value
                expected,expected_parents=self._inventory[path]
                need(leaf==expected and observed_parents==expected_parents,'final canonical identity closure differs')
            need(parents==self.parents and leaves==self.identities,'complete final leaf/ancestor closure differs')
            record.update(completed=True,leaf_count=len(leaves),parent_count=len(parents))
            return record
        except BaseException as error:
            record['error']={'type':type(error).__name__,'message':str(error)}
            self.failures.append(record);self._phase='failed'
            raise CaptureFailure(error,record)from error

    def reread_all(self):
        need(self._phase=='read','independent full second read requires completed first read and is single use')
        self._phase='rereading'
        try:
            need(set(self.buffers)==set(self.pins),'complete retained first-read map required')
            for path in sorted(self.pins):self._read(path,True)
            self._phase='reread';closure=self.finish()
            return {'schema':'persistent_string_promotion_boundary_independent_canonical_capture_v1',
                    'file_count':len(self.pins),'total_bytes':self.total,'input_refs':dict(self.pins),
                    'leaf_identities':{p:dict(v) for p,v in self.identities.items()},
                    'parent_identities':{p:dict(v) for p,v in self.parents.items()},
                    'first_reads':self.first_reads,'second_reads':self.second_reads,'final_identity_closure':closure,
                    'two_complete_independently_opened_reads':True,'second_read_bytes_equal_retained_first_read':True,
                    'physical_canonical_identity_observed':True,'archive_decoded':False,
                    'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
        except BaseException:
            self._phase='failed';raise
