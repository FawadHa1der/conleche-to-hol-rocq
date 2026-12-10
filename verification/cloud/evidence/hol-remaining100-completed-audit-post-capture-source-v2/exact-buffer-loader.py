import hashlib,os,stat,sys
from pathlib import Path
def require(value,message):
    if not value:raise ValueError(message)

def regular_bytes(path,expected):
    """Canonical ancestors plus one no-follow regular descriptor; no import yet."""
    path=Path(path)
    require(path.is_absolute() and str(path)==str(Path(str(path))) and '..'not in path.parts,'canonical absolute input')
    def ident(st):return (st.st_dev,st.st_ino,st.st_mode,st.st_nlink,st.st_size,st.st_mtime_ns,st.st_ctime_ns)
    parents={}
    for p in reversed(path.parents):
        st=p.lstat();require(stat.S_ISDIR(st.st_mode) and p.resolve(strict=True)==p,'real canonical source ancestor')
        parents[p]=(st.st_dev,st.st_ino,st.st_mode,st.st_nlink)
    before=path.lstat();require(stat.S_ISREG(before.st_mode)and before.st_nlink==1,'exclusive regular source input')
    fd=os.open(path,os.O_RDONLY|os.O_NONBLOCK|os.O_NOFOLLOW)
    try:
        require(ident(before)==ident(os.fstat(fd)),'source changed before read')
        chunks=[]
        while True:
            block=os.read(fd,1024*1024)
            if not block:break
            chunks.append(block)
        require(ident(before)==ident(os.fstat(fd)),'source changed during read')
    finally:os.close(fd)
    require(ident(before)==ident(path.lstat()),'source changed after read')
    for p,old in parents.items():
        st=p.lstat();require(old==(st.st_dev,st.st_ino,st.st_mode,st.st_nlink)and p.resolve(strict=True)==p,'source ancestor changed')
    content=b''.join(chunks)
    require(hashlib.sha256(content).hexdigest()==expected,'wrong source bytes '+str(path))
    return content
PYTHON=Path('/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12')
PYTHON_SHA='fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'
TARGET=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-completed-audit-post-capture-source-v2/capture.py')
TARGET_SHA='9edcbffa5b4b3e8fb6b82f2a979a614c5701cd0a0e70c336cd076d86e43c9398'
require(sys.flags.isolated and sys.flags.ignore_environment and sys.flags.no_user_site and sys.flags.optimize==0 and sys.dont_write_bytecode,'isolated unoptimized Python -I -B required')
for name,value in os.environ.items():
    require(not value or not(name in ('PYTHONPATH','PYTHONHOME','PYTHONSTARTUP','PYTHONOPTIMIZE','COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM','GLIBC_TUNABLES')or name.startswith(('LD_','DYLD_'))),'active runtime override '+name)
require(Path(sys.executable).resolve(strict=True)==PYTHON,'selected interpreter differs')
regular_bytes(PYTHON,PYTHON_SHA)
SELF=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-completed-audit-post-capture-source-v2/exact-buffer-loader.py')
require(sys.orig_argv[1:4]==['-I','-B','-c'] and type(sys.orig_argv[4])is str,'exact retained -c loader buffer required')
loader_buffer=sys.orig_argv[4].encode('utf-8')
loader_sha=hashlib.sha256(loader_buffer).hexdigest()
require(regular_bytes(SELF,loader_sha)==loader_buffer,'loader command/source mismatch')
content=regular_bytes(TARGET,TARGET_SHA)
exec(compile(content,str(TARGET),'exec',dont_inherit=True,optimize=0),{'__name__':'__main__','__file__':str(TARGET),
    '_SOURCE_REF':{'path':str(TARGET),'sha256':TARGET_SHA},'_LOADER_REF':{'path':str(SELF),'sha256':loader_sha}})
