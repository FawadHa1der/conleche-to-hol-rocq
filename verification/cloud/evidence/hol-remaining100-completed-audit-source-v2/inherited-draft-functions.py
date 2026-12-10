def require(value,message):
    if not value:raise ValueError(message)

def integer(value,name,positive=False):
    require(type(value)is int and value>=(1 if positive else 0),'invalid integer '+name)
    return value

def timestamp(value):
    require(type(value)is str,'timestamp must be text')
    value=datetime.datetime.fromisoformat(value)
    require(value.utcoffset()==datetime.timedelta(0),'UTC timestamp required')
    return value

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

def load_pure_buffers(buffers):
    """No sys.path insertion and no filesystem reload of checked local code."""
    require(set(buffers)==set(PURE_PINS),'incomplete retained import buffers')
    require(not any(n in sys.modules for n in (*LOAD_ORDER,AUDITOR)),'local audit module already imported')
    for name in LOAD_ORDER:
        module=types.ModuleType(name);module.__file__=str(CLOUD/(name+'.py'));module.__package__=''
        sys.modules[name]=module
        exec(compile(buffers[name],module.__file__,'exec',dont_inherit=True,optimize=0),module.__dict__)
    return sys.modules['hol_remaining100_snapshot_v2']

def reference(snapshot,ref,expected_path=None):
    require(type(ref)is dict and set(ref)=={'path','sha256'},'exact reference fields')
    path=ref['path'];digest=ref['sha256']
    require(type(path)is str and Path(path).is_absolute()and str(Path(path))==path and '..'not in Path(path).parts,'canonical reference path')
    require(type(digest)is str and re.fullmatch('[0-9a-f]{64}',digest)is not None,'reference SHA256 required')
    require(expected_path is None or path==str(expected_path),'reference path differs')
    p=Path(path)
    for parent in reversed(p.parents):require(stat.S_ISDIR(parent.lstat().st_mode)and parent.resolve(strict=True)==parent,'reference ancestor alias')
    st=p.lstat();require(stat.S_ISREG(st.st_mode)and st.st_nlink==1 and p.resolve(strict=True)==p,'reference must be exclusive regular canonical file')
    return snapshot.json(path,digest)

def false_flags(value):
    require(value.get('proof_acceptance')is False and value.get('full_port_complete')is False,'scheduling evidence claims proof acceptance')

def leader(value):
    require(type(value)is dict and set(value)=={'pid','pgrp','ppid','start_ticks','rss_bytes','state'},'leader shape')
    for key in ('pid','pgrp','start_ticks'):integer(value[key],key,True)
    for key in ('ppid','rss_bytes'):integer(value[key],key)
    require(value['pid']==value['pgrp'] and type(value['state'])is str and len(value['state'])==1 and value['state']in'RSDZTWtXxKWPI','leader group/state')
    return value

def identity_key(row):
    leader(row);return(row['pid'],row['pgrp'],row['start_ticks'])

def parse_observation(row):
    require(type(row)is dict and set(row)in ({'pid','pgrp','start_ticks','state','raw_stat'},{'pid','ppid','pgrp','start_ticks','state','raw_stat'}),'absence row shape')
    integer(row['pid'],'observed PID',True);raw=row['raw_stat'];require(type(raw)is str and '\x00'not in raw,'raw process text')
    header,separator,tail=raw.rstrip('\n').rpartition(') ');prefix,opening,_=header.partition(' (')
    require(separator and opening and prefix==str(row['pid']),'raw process header')
    parts=tail.split();require(len(parts)>=50 and len(parts[0])==1 and parts[0]in'RSDZTWtXxKWPI','raw process fields')
    require(all(re.fullmatch('-?[0-9]+',v)is not None for v in parts[1:]),'raw numeric process fields')
    values={'pid':row['pid'],'ppid':int(parts[1]),'pgrp':int(parts[2]),'start_ticks':int(parts[19]),'state':parts[0],'raw_stat':raw}
    require(values['ppid']>=0 and values['pgrp']>=0 and values['start_ticks']>=0 and int(parts[3])>=0,'negative process identity')
    require(all(type(row[k])is type(values[k])and row[k]==values[k]for k in row),'raw/structured absence differs')
    return values
