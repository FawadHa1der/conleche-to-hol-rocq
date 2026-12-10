"""Additive source construction; no observer execution or artifact observation."""
from pathlib import Path
import hashlib

C=Path(__file__).resolve().parents[2]
prior=C/'hol_stage2_artifact_observer_v1.py'
assert hashlib.sha256(prior.read_bytes()).hexdigest()=='fec9467d620ba754e253fa1b0adfae7c496eb057c38771a8c131ba4efcd85aff'
source=prior.read_text()
source=source.replace("path=PurePosixPath(value)","require(value.startswith('/')and not value.startswith('//'),'exactly one leading slash required')\n    path=PurePosixPath(value)",1)
start=source.index('    def raw_identity(self,path):')
end=source.index('    def resolve(self,path):',start)
source=source[:start]+'''    def record_identity(self,path,row):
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

''' +source[end:]
source=source.replace("target=row['link_target']\n                if target.startswith('/')", "target=row['link_target']\n                require(not target.startswith('//'),'double-leading-slash symlink target refused')\n                if target.startswith('/')",1)
start=source.index('    def bind(self,path):')
end=source.index('    def complete_paths(self):',start)
source=source[:start]+'''    def bind(self,path):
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

''' +source[end:]
source=source.replace('self.ops.close(parent);parent=child','previous=parent;parent=child\n                self.ops.close(previous)',1)
source=source.replace('SOURCE-ONLY readonly artifact producer candidate for G04.','SOURCE-ONLY readonly artifact producer candidate V2 for G04.',1)
source=source.replace('Actual readonly syscall surface. Never instantiated by fictional tests.','Actual readonly syscall surface; exercised only through owned-fixture guards.',1)
out=C/'hol_stage2_artifact_observer_v2.py'
with out.open('x')as stream:stream.write(source)
print(hashlib.sha256(out.read_bytes()).hexdigest())
