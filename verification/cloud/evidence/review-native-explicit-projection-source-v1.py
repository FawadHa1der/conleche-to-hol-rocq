"""Independent bounded repository-only projection review; no actual runtime facts."""
import ast, collections, contextlib, copy, dataclasses, fcntl, gc, hashlib, io, json, math, os, re, resource, socket, stat, subprocess, sys, tomllib, types
from pathlib import Path
from unittest.mock import patch

C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
OUT=C/'evidence/native-explicit-projection-independent-source-v1'
PACK=C/'evidence/native-explicit-projection-source-v1'
resource.setrlimit(resource.RLIMIT_AS,(1024**3,1024**3))
PINS={}; BUFFERS={}; DENIED=[]
def require(v,m):
    if not v:raise ValueError(m)
def identity(s):return [s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns]
def bind(path,expected=None,size=None,retain=False,old=None):
    p=Path(path);require(p.is_relative_to(C) and p.resolve()==p,'repository canonical input '+str(p))
    a=p.lstat();require(stat.S_ISREG(a.st_mode) and a.st_nlink==1,'regular single-link input')
    h=hashlib.sha256();n=0;parts=[]
    with p.open('rb')as f:
        while True:
            b=f.read(1024*1024)
            if not b:break
            h.update(b);n+=len(b)
            if retain:parts.append(b)
    z=identity(p.lstat());require(identity(a)==z,'changing input')
    row={'bytes':n,'sha256':h.hexdigest(),'identity':z}
    require(expected is None or row['sha256']==expected,'hash mismatch '+str(p))
    require(size is None or size==n,'size mismatch')
    require(old is None or old==row,'author retained identity changed '+str(p))
    require(str(p) not in PINS or PINS[str(p)]==row,'review input changed')
    PINS[str(p)]=row
    if retain:BUFFERS[str(p)]=b''.join(parts);return BUFFERS[str(p)]
    return row
def strict(raw):
    def pairs(rows):
        d={}
        for k,v in rows:require(k not in d,'duplicate JSON key');d[k]=v
        return d
    return json.loads(raw,object_pairs_hook=pairs,parse_constant=lambda v:require(False,'nonfinite JSON'))
def read(path,expected=None):return strict(bind(path,expected,retain=True))
def save(name,value):
    p=OUT/name
    with p.open('x')as f:json.dump(value,f,indent=2,sort_keys=True,allow_nan=False);f.write('\n')
def deny(name):
    def stop(*a,**kw):DENIED.append(name);raise RuntimeError('source-only forbidden '+name)
    return stop
@contextlib.contextmanager
def pure():
    names=['builtins.open','io.open','os.open','os.stat','os.lstat','os.listdir','os.scandir','os.walk','os.readlink','os.mkdir','os.makedirs','os.unlink','os.rename','os.replace','os.chmod','os.link','os.symlink','subprocess.Popen','subprocess.run','subprocess.call','os.system','os.fork','os.posix_spawn','os.kill','os.killpg','os.waitpid','fcntl.flock','fcntl.lockf','socket.socket','socket.create_connection']
    with contextlib.ExitStack()as s:
        for name in names:s.enter_context(patch(name,side_effect=deny(name)))
        yield
def load(name,raw):
    m=types.ModuleType(name);m.__file__=str(C/(name+'.py'));sys.modules[name]=m
    exec(compile(raw,m.__file__,'exec'),m.__dict__);return m
def plain(x):return json.loads(json.dumps(x,sort_keys=True,allow_nan=False))

class DAG:
    """Independent strict DAG reader and direct pretty-JSON byte streamer."""
    def __init__(self,index):
        require(type(index)is dict and set(index)=={'schema','root','nodes'},'DAG schema')
        require(index['schema']=='lossless_plain_JSON_value_DAG_v1','DAG version')
        self.rows=index['nodes'];self.root=index['root'];self.cache={}
        require(type(self.rows)is list and self.rows,'nonempty DAG')
        require(type(self.root)is int and 0<=self.root<len(self.rows),'root reference')
        for i,row in enumerate(self.rows):
            require(type(row)is list and len(row) in (1,2),'node shape')
            k=row[0];require(type(k)is str,'kind string')
            if k=='null':require(len(row)==1,'null arity');continue
            require(len(row)==2,'node arity');v=row[1]
            if k in ('array','object'):
                require(type(v)is list,'children array')
                if k=='object':
                    require(all(type(p)is list and len(p)==2 and type(p[0])is str for p in v),'object pairs')
                    keys=[p[0] for p in v];require(keys==sorted(set(keys)),'unique sorted keys')
                    refs=[p[1]for p in v]
                else:refs=v
                require(all(type(n)is int and 0<=n<i for n in refs),'topological references')
            elif k=='float':require(type(v)is str and math.isfinite(float.fromhex(v)) and float.fromhex(v).hex()==v,'finite canonical float')
            else:require(k in ('string','integer','bool') and type(v)is {'string':str,'integer':int,'bool':bool}[k],'primitive type')
        seen=set();todo=[self.root]
        while todo:
            n=todo.pop()
            if n in seen:continue
            seen.add(n);r=self.rows[n]
            if r[0]=='array':todo.extend(r[1])
            elif r[0]=='object':todo.extend(p[1]for p in r[1])
        require(len(seen)==len(self.rows),'unreachable node')
    def get(self,n,key):
        r=self.rows[n];require(r[0]=='object','object lookup');return dict(r[1])[key]
    def array(self,n):require(self.rows[n][0]=='array','array lookup');return self.rows[n][1]
    def value(self,n):
        if n in self.cache:return self.cache[n]
        r=self.rows[n];k=r[0]
        if k=='null':v=None
        elif k=='array':v=[self.value(c)for c in r[1]]
        elif k=='object':v={a:self.value(c)for a,c in r[1]}
        elif k=='float':v=float.fromhex(r[1])
        else:v=r[1]
        self.cache[n]=v;return v
    def field(self,n,key):return self.value(self.get(n,key))
    def stream(self,n,depth=0):
        row=self.rows[n];kind=row[0]
        if kind not in ('array','object'):
            v=None if kind=='null' else float.fromhex(row[1])if kind=='float' else row[1]
            yield json.dumps(v,ensure_ascii=True,allow_nan=False);return
        data=row[1];left,right=('[',']')if kind=='array'else('{','}')
        yield left
        if data:
            yield '\n'
            for i,item in enumerate(data):
                if i:yield ',\n'
                yield '  '*(depth+1)
                if kind=='object':yield json.dumps(item[0],ensure_ascii=True)+': ';child=item[1]
                else:child=item
                yield from self.stream(child,depth+1)
            yield '\n'+'  '*depth
        yield right
    def raw_digest(self):
        h=hashlib.sha256();chunks=[];n=0;pending=0
        for s in self.stream(self.root):
            b=s.encode();chunks.append(b);n+=len(b);pending+=len(b)
            if pending>=1024*1024:h.update(b''.join(chunks));chunks=[];pending=0
        h.update(b''.join(chunks));h.update(b'\n');return {'bytes':n+1,'sha256':h.hexdigest()}

def pin_candidate():
    candidate=read(C/'native-explicit-target-projection-source-v1.json','f4da4bd1bf1034304474fbc0c7821b2ea0b673a7b185595e369c2f021c5f7bc2')
    manifest=read(PACK/'manifest.json','2472b84262681047baa8f6b47c8eb6adf09b10acaa63f01f9a703a15e76b1d42')
    for name,row in manifest['files'].items():bind(PACK/name,row['sha256'],row['bytes'])
    for name,row in candidate['references'].items():bind(C/name,row['sha256'],row['bytes'])
    inputs=read(PACK/'input-pins.json')
    for name,row in inputs.items():bind(name,row['sha256'],row['bytes'],old=row)
    require(len(inputs)==3316,'complete input count')
    for name,row in candidate['original_raw_calculations_preserved'].items():bind(C/name,row['sha256'],row['bytes'])
    return candidate,inputs

def index_checks(candidate):
    receipt=[]
    for label in ('frontier','projection'):
        p=C/f'evidence/native-explicit-projection-indexed-v1/{label}.indexed.json'
        row=candidate['references'][str(p.relative_to(C))];b=bind(p,row['sha256'],row['bytes'],retain=True)
        dag=DAG(strict(b));del BUFFERS[str(p)],b;gc.collect()
        got=dag.raw_digest();rel=next(n for n in candidate['original_raw_calculations_preserved']if n.endswith('/'+label+'.json'))
        require(got==candidate['original_raw_calculations_preserved'][rel],'exact independently reconstructed bytes')
        receipt.append({'label':label,'nodes':len(dag.rows),**got});print(json.dumps(receipt[-1]),flush=True)
        del dag;gc.collect()
    positive={'schema':'lossless_plain_JSON_value_DAG_v1','root':6,'nodes':[['bool',True],['integer',1],['float','0x1.0000000000000p+0'],['string','λ'],['null'],['array',[0,1,2,3,4]],['object',[['a',5],['again',5]]]]}
    d=DAG(positive);v={'a':[True,1,1.0,'λ',None],'again':[True,1,1.0,'λ',None]};raw=(json.dumps(v,indent=2,sort_keys=True)+'\n').encode()
    require(d.raw_digest()=={'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()},'typed independent streamer fixture')
    bad=[{'root':True},{'nodes':[['integer',True]] ,'root':0},{'nodes':[['array',[0]]],'root':0},{'nodes':[['float','nan']],'root':0},{'nodes':[['null'],['object',[['x',0],['x',0]]]],'root':1},{'nodes':[['null'],['array',[True]]],'root':1},{'nodes':[['null'],['string','unused']],'root':0},{'nodes':[['string',7]],'root':0},{'nodes':[['null',1]],'root':0},{'nodes':[['null'],['object',[['z',0],['a',0]]]],'root':1}]
    for changes in bad:
        v=copy.deepcopy(positive);v.update(changes)
        try:DAG(v)
        except ValueError:pass
        else:raise ValueError('bad DAG accepted')
    save('independent-index-reconstruction.json',{'records':receipt,'positive_fixtures':1,'negative_fixtures':len(bad),'raw_expansion_written':False,'actual_runtime_operation':False,'full_port_complete':False})

if __name__=='__main__':
    OUT.mkdir(exist_ok=False)
    candidate,inputs=pin_candidate();save('input-pins-before.json',PINS)
    print(json.dumps({'phase':'pins','checked':len(PINS)}),flush=True)
    index_checks(candidate)
    save('index-phase-pins.json',PINS)
