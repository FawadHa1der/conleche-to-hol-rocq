"""Readonly artifact observer CLI source candidate for G04.

The CLI implements only the frozen --catalog interface. Actual invocation
requires separate root-selected inputs and ordinary linux_job admission. Tests
execute selected source AST with in-memory or guarded, exclusively owned
synthetic files; no toolchain, proof artifact, process, resource, library map or
lock has been observed by this producer candidate.
"""
import hashlib
import json
import math
import os
from pathlib import PurePosixPath
import re
import stat
import sys

SCHEMA='hol_stage2_complete_artifact_observations_v1'
SCOPE='finite_before_after_content_identity_alias_membership'
MAX_CATALOG_BYTES=8*2**20
MAX_FILES=50000
MAX_ROOTS=256
MAX_PATHS=50000
MAX_ENTRIES=100000
MAX_PATH_TEXT_BYTES=16*2**20
MAX_FILE_BYTES=2*2**30
MAX_TOTAL_READ_BYTES=64*2**30
CHUNK_BYTES=2**20
FORBIDDEN_ROOTS=('/proc','/sys','/dev')


def require(ok,message):
    if not ok:raise ValueError(message)


def canonical_json(value):return json.dumps(value,sort_keys=True,separators=(',',':'),ensure_ascii=True).encode()+b'\n'


def strict_json(raw):
    def pairs(items):
        result={}
        for name,value in items:
            require(name not in result,'duplicate JSON key');result[name]=value
        return result
    def invalid(value):raise ValueError('nonfinite JSON number')
    def finite(value):
        number=float(value);require(math.isfinite(number),'overflow JSON number');return number
    return json.loads(raw,object_pairs_hook=pairs,parse_constant=invalid,parse_float=finite)


def path_text(value):
    require(type(value)is str and value.isascii()and len(value)<=4096,'path must be bounded ASCII text')
    require(value.startswith('/')and not value.startswith('//'),'exactly one leading slash required')
    path=PurePosixPath(value)
    require(path.is_absolute()and str(path)==value and '..'not in path.parts and not any(ord(c)<32 or ord(c)==127 for c in value),'noncanonical absolute path')
    require(not any(path==PurePosixPath(root)or PurePosixPath(root)in path.parents for root in FORBIDDEN_ROOTS),'resource/special filesystem path outside artifact scope')
    return path


def child_name(value):
    require(type(value)is str and len(value)<=255 and re.fullmatch('[A-Za-z0-9_.-]+',value)and value not in('.','..'),'unrepresentable membership entry')
    return value


def catalog_from_bytes(raw):
    require(type(raw)is bytes and 0<len(raw)<=MAX_CATALOG_BYTES,'catalog size/type bound')
    catalog=strict_json(raw)
    require(type(catalog)is dict and set(catalog)=={'schema','files','roots','scope'},'wrong closed catalog shape')
    require(catalog['schema']=='hol_stage2_artifact_observation_catalog_v1'and catalog['scope']==SCOPE,'wrong catalog scope')
    for key,limit in (('files',MAX_FILES),('roots',MAX_ROOTS)):
        values=catalog[key]
        require(type(values)is list and 0<len(values)<=limit and all(type(v)is str for v in values),'catalog count/type bound')
        require(values==sorted(set(values)),'catalog paths not sorted unique')
        for value in values:path_text(value)
    require('/'not in catalog['roots'],'unbounded filesystem-root inventory forbidden')
    for filename in catalog['files']:
        path=path_text(filename)
        require(any(path_text(root)in path.parents for root in catalog['roots']),'artifact outside declared bounded lexical inventory roots')
    return catalog


def natural(value,positive=False):
    require(type(value)is int and value>=(1 if positive else 0),'invalid stat integer')
    return value


def stat_record(value,target=None):
    for key in ('st_dev','st_ino','st_mode','st_nlink','st_size','st_mtime_ns','st_ctime_ns'):
        natural(getattr(value,key),key in('st_ino','st_nlink'))
    kind=stat.S_IFMT(value.st_mode)
    require(kind in(stat.S_IFREG,stat.S_IFDIR,stat.S_IFLNK),'special artifact path refused before byte access')
    directory=kind==stat.S_IFDIR
    if not directory:require(value.st_nlink==1,'hardlinked regular/symlink artifact refused')
    if kind==stat.S_IFLNK:
        require(type(target)is str and target and target.isascii()and not any(ord(c)<32 or ord(c)==127 for c in target),'invalid symlink text')
    else:require(target is None,'unexpected symlink target')
    return {'kind':{stat.S_IFREG:'regular',stat.S_IFDIR:'directory',stat.S_IFLNK:'symlink'}[kind],
            'dev':value.st_dev,'ino':value.st_ino,'mode':value.st_mode,'nlink':value.st_nlink,
            'size':None if directory else value.st_size,'mtime_ns':None if directory else value.st_mtime_ns,
            'ctime_ns':None if directory else value.st_ctime_ns,'link_target':target}


class _OS:
    """Actual readonly syscall surface; exercised only through owned-fixture guards."""
    lstat=staticmethod(os.lstat)
    readlink=staticmethod(os.readlink)
    open=staticmethod(os.open)
    close=staticmethod(os.close)
    fstat=staticmethod(os.fstat)
    read=staticmethod(os.read)
    listdir=staticmethod(os.listdir)


class _Capture:
    """One finite pass; IO injection is private and used only by source fixtures."""
    def __init__(self,ops):
        self.ops=ops;self.raw={};self.paths={};self.files={};self.trees={};self.total_bytes=0;self.entries=0;self.path_bytes=0

    def record_identity(self,path,row):
        path_text(path)
        if path in self.raw:require(self.raw[path]==row,'path identity changed within one observation pass')
        require(path in self.raw or len(self.raw)<MAX_PATHS,'path identity count bound')
        if path not in self.raw:
            self.path_bytes+=len(path);require(self.path_bytes<=MAX_PATH_TEXT_BYTES,'total identity path text bound')
        self.raw[path]=row
        return row

    def entry_identity(self,parent,name):
        """No-follow metadata for one component under an already anchored FD."""
        require(type(name)is str and name not in('','.','..')and '/'not in name,'invalid anchored component')
        first=self.ops.lstat(name,dir_fd=parent)
        target=self.ops.readlink(name,dir_fd=parent)if stat.S_ISLNK(first.st_mode)else None
        row=stat_record(first,target)
        require(stat_record(self.ops.lstat(name,dir_fd=parent),target)==row,'path changed around lstat/readlink')
        return row

    def raw_identity(self,path):
        """Capture metadata without following any ancestor symlink in a syscall.

        Every non-root metadata call is one dir_fd-relative component. Canonical
        parents are opened O_NOFOLLOW|O_DIRECTORY and matched to captured inode
        identity before the next component. A leaf may itself be a symlink.
        """
        path_text(path)
        flags=os.O_RDONLY|os.O_NONBLOCK|os.O_NOFOLLOW|os.O_CLOEXEC|os.O_DIRECTORY
        parent=None
        try:
            parent=self.ops.open('/',flags)
            row=stat_record(self.ops.fstat(parent))
            require(row['kind']=='directory','filesystem root is not a directory')
            self.record_identity('/',row)
            components=list(PurePosixPath(path).parts[1:]);current=''
            for index,name in enumerate(components):
                current+='/'+name;path_text(current)
                row=self.record_identity(current,self.entry_identity(parent,name))
                if index==len(components)-1:break
                require(row['kind']=='directory','metadata ancestor is not a canonical directory')
                child=self.ops.open(name,flags,dir_fd=parent)
                try:require(stat_record(self.ops.fstat(child))==row,'descriptor differs from captured canonical inode')
                except BaseException:self.ops.close(child);raise
                previous=parent;parent=child
                self.ops.close(previous)
            return row
        finally:
            if parent is not None:self.ops.close(parent)

    def resolve(self,path):
        pending=list(path_text(path).parts[1:]);resolved=[];hops=0
        self.raw_identity('/')
        while pending:
            part=pending.pop(0)
            if part in('','.'):continue
            if part=='..':
                require(resolved,'symlink escapes filesystem root');resolved.pop();continue
            candidate='/'+ '/'.join(resolved+[part]);row=self.raw_identity(candidate)
            if row['kind']=='symlink':
                hops+=1;require(hops<=40,'symlink cycle or excessive chain')
                target=row['link_target']
                require(not target.startswith('//'),'double-leading-slash symlink target refused')
                if target.startswith('/'):resolved=[]
                pending=target.split('/')+pending
            else:
                require(not pending or row['kind']=='directory','nondirectory path ancestor')
                resolved.append(part)
        target='/'+ '/'.join(resolved);path_text(target)
        require(self.raw_identity(target)['kind']!='symlink','canonical target still aliases')
        return target

    def bind(self,path):
        path=str(path_text(path))
        if path=='/':target='/';before=self.raw_identity('/')
        else:
            lexical_parent=str(PurePosixPath(path).parent)
            parent=self.resolve(lexical_parent)
            leaf=str(PurePosixPath(parent)/PurePosixPath(path).name)
            before=self.raw_identity(leaf)
            target=self.resolve(path)
            require(self.resolve(lexical_parent)==parent,'lexical parent alias changed during traversal')
            require(self.raw_identity(leaf)==before,'lexical identity changed during alias traversal')
            self.record_identity(path,before)
        row={**before,'canonical_path':target}
        if path in self.paths:require(self.paths[path]==row,'canonical alias changed within observation')
        self.paths[path]=row
        for ancestor in PurePosixPath(path).parents:
            if str(ancestor)not in self.paths:self.bind(str(ancestor))
        return target,row

    def complete_paths(self):
        while set(self.raw)-set(self.paths):
            for path in sorted(set(self.raw)-set(self.paths)):self.bind(path)

    def open_canonical(self,path,directory=False):
        """Walk canonical components using anchored no-follow directory FDs."""
        target,expected=self.bind(path)
        require(target==path,'FD target must already be canonical')
        expected_kind='directory'if directory else'regular'
        require(expected['kind']==expected_kind,'wrong file kind before descriptor open')
        flags=os.O_RDONLY|os.O_NONBLOCK|os.O_NOFOLLOW|os.O_CLOEXEC
        parent=None
        try:
            parent=self.ops.open('/',flags|os.O_DIRECTORY)
            require(stat_record(self.ops.fstat(parent))==self.raw_identity('/'),'root directory descriptor identity changed')
            components=list(PurePosixPath(path).parts[1:])
            if not components:
                require(directory,'filesystem root cannot be artifact bytes');result=parent;parent=None;return result
            current=''
            for index,name in enumerate(components):
                current+='/'+name
                is_directory=index<len(components)-1 or directory
                before=self.raw_identity(current)
                require(before['kind']==('directory'if is_directory else'regular'),'noncanonical descriptor ancestor/leaf')
                child=self.ops.open(name,flags|(os.O_DIRECTORY if is_directory else 0),dir_fd=parent)
                try:require(stat_record(self.ops.fstat(child))==before,'descriptor differs from captured canonical inode')
                except BaseException:self.ops.close(child);raise
                previous=parent;parent=child
                self.ops.close(previous)
            result=parent;parent=None;return result
        finally:
            if parent is not None:self.ops.close(parent)

    def hash_file(self,path):
        target,leaf=self.bind(path)
        require(leaf['kind']in('regular','symlink'),'catalog file is not regular or a regular-file alias')
        expected=self.raw_identity(target)
        require(expected['kind']=='regular'and expected['size']<=MAX_FILE_BYTES,'file byte-size bound')
        fd=self.open_canonical(target);digest=hashlib.sha256();count=0
        try:
            while True:
                block=self.ops.read(fd,CHUNK_BYTES)
                require(type(block)is bytes and len(block)<=CHUNK_BYTES,'invalid readonly stream block')
                if not block:break
                count+=len(block);self.total_bytes+=len(block)
                require(count<=expected['size']and self.total_bytes<=MAX_TOTAL_READ_BYTES,'byte read exceeded captured size or total bound')
                digest.update(block)
            require(count==expected['size'],'byte stream shorter than captured regular size')
            require(stat_record(self.ops.fstat(fd))==expected,'file identity changed across byte read')
        finally:self.ops.close(fd)
        self.bind(path);self.bind(target)
        self.files[path]=digest.hexdigest()

    def inventory(self,root):
        canonical,identity=self.bind(root)
        require(identity['kind']=='directory','inventory root is a directory alias or non-directory')
        members={};pending=[root]
        while pending:
            directory=pending.pop();target,row=self.bind(directory)
            require(row['kind']=='directory','recursive inventory crossed a directory alias')
            fd=self.open_canonical(target,directory=True)
            try:
                names=self.ops.listdir(fd)
                require(type(names)is list and len(names)==len(set(names)),'duplicate/invalid directory listing')
                for name in names:child_name(name)
                names=sorted(names)
                require(stat_record(self.ops.fstat(fd))==self.raw_identity(target),'directory descriptor changed around listing')
            finally:self.ops.close(fd)
            self.bind(directory)
            for name in names:
                self.entries+=1;require(self.entries<=MAX_ENTRIES,'recursive membership count bound')
                path=str(PurePosixPath(directory)/name);resolved,entry=self.bind(path)
                if entry['kind']=='symlink':require(self.raw_identity(resolved)['kind']=='regular','recursive directory aliases refused')
                relative=str(PurePosixPath(path).relative_to(PurePosixPath(root)))
                members[relative]={'kind':entry['kind'],'canonical_path':resolved}
                if entry['kind']=='directory':pending.append(path)
        self.trees[root]=members

    def snapshot(self,catalog):
        for root in catalog['roots']:self.inventory(root)
        for path in catalog['files']:self.hash_file(path)
        self.complete_paths()
        # Check identities after all byte and membership operations; retain full
        # maps rather than only a digest summary. A second pass follows outside.
        for path,expected in list(self.paths.items()):
            self.bind(path);require(self.paths[path]==expected,'final identity changed')
        self.complete_paths()
        # Membership is the terminal guard after all byte/identity callbacks.
        # Regular-file additions do not change retained directory identity.
        original_trees=dict(self.trees)
        for root,expected in original_trees.items():
            self.inventory(root);require(self.trees[root]==expected,'terminal recursive membership changed')
        require(set(self.paths)==set(self.raw),'terminal membership introduced unbound alias identities')
        for root,members in self.trees.items():
            descendants={str(PurePosixPath(path).relative_to(PurePosixPath(root)))for path in self.paths if path!=root and PurePosixPath(root)in PurePosixPath(path).parents}
            require(set(members)==descendants,'captured alias/ancestor introduces unenumerated tree descendant')
        return {'files':self.files,'paths':self.paths,'trees':self.trees}


def _observe_with_ops(raw,ops):
    """Private complete algorithm; fictional fixtures use an in-memory backend."""
    catalog=catalog_from_bytes(raw)
    before=_Capture(ops).snapshot(catalog)
    after=_Capture(ops).snapshot(catalog)
    require(before==after,'finite artifact observations changed across complete passes')
    return {'schema':SCHEMA,'before':before,'after':after,'observer_receipt_member':'observation-job/receipt.json','scope':SCOPE}


def _production_bytes(catalog_bytes):
    """Operational candidate body: intentionally never called in source testing."""
    return canonical_json(_observe_with_ops(catalog_bytes,_OS()))


def _catalog_ingress(path,ops):
    """Bounded canonical catalog bytes plus complete initial path identities."""
    path=str(path_text(path));capture=_Capture(ops)
    target,row=capture.bind(path)
    require(target==path and row['kind']=='regular','catalog must be a canonical regular file')
    expected=capture.raw[path]
    require(0<expected['size']<=MAX_CATALOG_BYTES,'catalog ingress byte-size bound')
    fd=capture.open_canonical(path);blocks=[];count=0
    try:
        while True:
            wanted=min(CHUNK_BYTES,MAX_CATALOG_BYTES-count+1)
            block=ops.read(fd,wanted)
            require(type(block)is bytes and len(block)<=wanted,'invalid catalog stream block')
            if not block:break
            count+=len(block)
            require(count<=expected['size']and count<=MAX_CATALOG_BYTES,'catalog bytes exceed captured size or bound')
            blocks.append(block)
        require(count==expected['size'],'catalog byte stream shorter than captured size')
        require(stat_record(ops.fstat(fd))==expected,'catalog identity changed across ingress read')
    finally:ops.close(fd)
    capture.bind(path);capture.complete_paths()
    return b''.join(blocks),dict(capture.paths)


def _observe_catalog_with_ops(path,source_path,interpreter_path,ops):
    """Source fixtures inject guarded IO; production binds all three CLI inputs."""
    selected=[str(path_text(p))for p in(path,source_path,interpreter_path)]
    require(len(set(selected))==3,'catalog/source/interpreter input paths collide')
    raw,initial_paths=_catalog_ingress(path,ops)
    catalog=catalog_from_bytes(raw)
    require(all(p in catalog['files']for p in selected),'catalog omits CLI catalog/source/interpreter input')
    document=_observe_with_ops(raw,ops)
    pin=hashlib.sha256(raw).hexdigest()
    for label in('before','after'):
        snapshot=document[label]
        require(snapshot['files'][path]==pin,'observed catalog bytes differ from ingress bytes')
        require(all(snapshot['paths'].get(p)==row for p,row in initial_paths.items()),'catalog ingress identities differ from complete observations')
    return canonical_json(document)


def _cli_with_ops(argv,interpreter_path,ops):
    require(type(argv)is list and len(argv)==3 and all(type(arg)is str for arg in argv)and argv[1]=='--catalog','exact --catalog command required')
    return _observe_catalog_with_ops(argv[2],argv[0],interpreter_path,ops)


def activate():
    # The frozen six-argument command selects isolated Python without bytecode
    # writes. Admission, exact source/interpreter input hashes, the shared lock,
    # deadlines and actual terminal collection belong to unchanged linux_job.
    require(sys.flags.isolated==1 and sys.flags.dont_write_bytecode==1 and sys.flags.ignore_environment==1 and sys.flags.no_user_site==1,'isolated -I -B interpreter required')
    raw=_cli_with_ops(sys.argv,sys.executable,_OS())
    written=sys.stdout.buffer.write(raw)
    require(type(written)is int and written==len(raw),'incomplete canonical stdout write')
    sys.stdout.buffer.flush()


if __name__=='__main__':activate()
