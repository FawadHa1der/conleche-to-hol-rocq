"""Fake-only descriptor, canonical source and same-buffer dispatch fixtures."""
from pathlib import Path, PurePosixPath
import ast, hashlib, json, stat, types, sys
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
SOURCE=C/'evidence/guard-hol-remaining100-completed-audit-v3.py'
OUT=C/'evidence/hol-remaining100-completed-audit-source-v3/buffer-tests-corrected'
text=SOURCE.read_text();tree=ast.parse(text)
nodes=[n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name in ('require','regular_bytes','load_pure_buffers')]
ns={'hashlib':hashlib,'stat':stat,'types':types}
exec(compile(ast.Module(body=nodes,type_ignores=[]),str(SOURCE),'exec'),ns)
config={}
def info(mode=stat.S_IFREG|0o444,nlink=1,size=3):
    return types.SimpleNamespace(st_dev=1,st_ino=10,st_mode=mode,st_nlink=nlink,st_size=size,st_mtime_ns=3,st_ctime_ns=4)
class FakePath:
    def __init__(self,x):self.raw=str(x)
    def __str__(self):return self.raw
    def __eq__(self,x):return isinstance(x,FakePath)and self.raw==x.raw
    def __hash__(self):return hash(self.raw)
    @property
    def parts(self):return PurePosixPath(self.raw).parts
    @property
    def parents(self):return tuple(FakePath(x)for x in PurePosixPath(self.raw).parents)
    def is_absolute(self):return self.raw.startswith('/')
    def lstat(self):
        isleaf=self.raw=='/fictional/source'
        calls=config.setdefault('calls',{});calls[self.raw]=calls.get(self.raw,0)+1
        v=info(size=len(config['bytes']))if isleaf else info(stat.S_IFDIR|0o755,nlink=2,size=0)
        if config.get('mutate'):config['mutate']('leaf'if isleaf else 'parent',calls[self.raw],v)
        return v
    def resolve(self,strict=True):
        return FakePath('/alias')if config.get('alias')==self.raw else self
class FakeOS:
    O_RDONLY=0;O_NONBLOCK=2048;O_NOFOLLOW=131072
    @staticmethod
    def open(path,flags):
        if str(path)!='/fictional/source' or flags!=FakeOS.O_RDONLY|FakeOS.O_NONBLOCK|FakeOS.O_NOFOLLOW:
            raise ValueError('no-follow exact source open')
        return 5
    @staticmethod
    def fstat(fd):
        config['fstats']=config.get('fstats',0)+1
        v=info(size=len(config['bytes']))
        if config.get('mutate'):config['mutate']('descriptor',config['fstats'],v)
        return v
    @staticmethod
    def read(fd,n):
        i=config.get('offset',0);b=config['bytes'][i:i+min(n,config.get('chunk',n))];config['offset']=i+len(b);return b
    @staticmethod
    def close(fd):config['closed']=True
ns['Path']=FakePath;ns['os']=FakeOS
results=[]
BLOCK=True
blocked=[]
def audit(event,args):
    if BLOCK and (event in ('open','os.listdir','os.scandir','subprocess.Popen','os.system')or event.startswith('socket.')):
        blocked.append(event);raise RuntimeError('prohibited actual access: '+event)
sys.addaudithook(audit)
def source_case(name,change=lambda:None,accepted=True):
    config.clear();config.update(bytes=b'abc');change()
    expected=config.get('expected',hashlib.sha256(config['bytes']).hexdigest())
    try:
        got=ns['regular_bytes']('/fictional/source',expected)
        okay=got==config['bytes'] and config.get('closed')is True;error=None
    except Exception as e:okay=False;error=type(e).__name__+': '+str(e)
    results.append({'name':name,'expected_accept':accepted,'actual_accept':okay,'pass':okay==accepted,'error':error})
source_case('retained exact source bytes')
source_case('multi-chunk retained same source',lambda:config.update(bytes=b'a'*(2*1024*1024+3),chunk=17))
source_case('wrong digest',lambda:config.update(expected='0'*64),False)
for name in ['/','/fictional']:
    source_case('source ancestor alias '+name,lambda n=name:config.update(alias=n),False)
for phase in ['leaf','descriptor','parent']:
    for field in ['st_dev','st_ino','st_mode','st_nlink']+([]if phase=='parent'else['st_size','st_mtime_ns','st_ctime_ns']):
        def change(p=phase,f=field):
            def mutate(actual,count,value):
                if actual==p and count==2:setattr(value,f,getattr(value,f)+1)
            config['mutate']=mutate
        source_case(phase+' identity changes '+field,change,False)
source_case('hard-linked source refused',lambda:config.update(mutate=lambda p,n,v:setattr(v,'st_nlink',2)if p=='leaf'else None),False)
source_case('special source refused',lambda:config.update(mutate=lambda p,n,v:setattr(v,'st_mode',stat.S_IFIFO|0o600)if p=='leaf'else None),False)
source_case('symlink source refused',lambda:config.update(mutate=lambda p,n,v:setattr(v,'st_mode',stat.S_IFLNK|0o777)if p=='leaf'else None),False)
source_case('descriptor substituted before read',lambda:config.update(mutate=lambda p,n,v:setattr(v,'st_ino',11)if p=='descriptor'and n==1 else None),False)

# Execute only the loader function, with compile and exec replaced. No module
# source byte string is interpreted. The returned module is a synthetic object.
realPath=Path
SNAP='hol_remaining100_snapshot_v2'
ns.update(Path=realPath,CLOUD=C,PURE_PINS={SNAP:'1','helper':'2','auditor':'3'},
          LOAD_ORDER=(SNAP,'helper'),AUDITOR='auditor')
def dispatch_case(name,mode=None,accepted=True):
    modules={};calls=[];buffers={SNAP:b'checked-snapshot','helper':b'checked-helper','auditor':b'checked-auditor'}
    if mode=='preexisting':modules['helper']=object()
    if mode=='missing':buffers.pop('helper')
    def compiler(content,filename,kind,**kwargs):
        calls.append(('compile',content,filename,kind,kwargs));return(content,filename)
    def executor(code,globals):
        calls.append(('exec',code))
        if mode=='late-helper' and globals['__name__']==SNAP:modules['helper']=object()
        if mode=='late-auditor':modules['auditor']=object()
    ns.update(sys=types.SimpleNamespace(modules=modules),compile=compiler,exec=executor)
    try:
        ns['load_pure_buffers'](buffers)
        okay=all(c[1]==buffers[SNAP if i==0 else'helper'] and c[4]=={'dont_inherit':True,'optimize':0}
                 for i,c in enumerate(c for c in calls if c[0]=='compile'))
        error=None
    except Exception as e:okay=False;error=type(e).__name__+': '+str(e)
    results.append({'name':name,'expected_accept':accepted,'actual_accept':okay,'pass':okay==accepted,
                    'compiled_buffer_count':sum(c[0]=='compile'for c in calls),'error':error})
dispatch_case('same retained helper buffers')
for mode in ['preexisting','missing','late-helper','late-auditor']:dispatch_case('dispatch refuses '+mode,mode,False)

# Source checks bind the strict process scanner to a separately reviewed source.
BLOCK=False
prior=(C/'evidence/launch-prefix1713-preparation-actual-v3.py').read_text();pt=ast.parse(prior)
for name in ['GroupScanRefusal','parse_fresh_proc_stat','scan_groups']:
    a=next(n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name==name)
    b=next(n for n in pt.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name==name)
    okay=ast.dump(a,include_attributes=False)==ast.dump(b,include_attributes=False)
    results.append({'name':'reviewed process AST unchanged '+name,'expected_accept':True,'actual_accept':okay,'pass':okay})
main=ast.get_source_segment(text,next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='main'))
steps=['context = validate_activation','observations = snapshot.finish()','memory = sys.modules',
       'disk = shutil.disk_usage','groups = scan_groups','write_record(ADMISSION','exec(compile(buffers[AUDITOR]']
positions=[main.index(x)for x in steps];okay=positions==sorted(positions)
results.append({'name':'admission source callback order','expected_accept':True,'actual_accept':okay,'pass':okay})
OUT.mkdir(exist_ok=False)
report={'schema':'hol_remaining100_completed_audit_buffer_pure_tests_v2','source_sha256':hashlib.sha256(text.encode()).hexdigest(),
        'cases':len(results),'passed':sum(r['pass']for r in results),'positive':sum(r['expected_accept']for r in results),
        'negative':sum(not r['expected_accept']for r in results),'results':results,
        'all_OS_filesystem_descriptors_and_compile_dispatch_fictional':True,'actual_helper_or_auditor_execution':False,
        'prohibited_access_attempts':blocked,
        'proof_acceptance':False,'full_port_complete':False}
(OUT/'result.json').open('x').write(json.dumps(report,sort_keys=True,indent=2)+'\n')
print(json.dumps({k:report[k]for k in ('cases','passed','positive','negative','source_sha256')}))
if report['passed']!=report['cases']:raise SystemExit(1)
