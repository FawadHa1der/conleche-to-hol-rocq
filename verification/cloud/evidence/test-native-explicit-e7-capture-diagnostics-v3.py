"""Pure fake-path/fake-descriptor diagnostics fixtures; no source leaf access."""
import ast,copy,hashlib,json,stat,types
from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
SOURCE=C/'evidence/capture-native-explicit-e7-source-v3.py'
tree=ast.parse(SOURCE.read_bytes())
names={'require','digest','ident','IdentityMismatch','check_identity','read_leaf'}
chosen=[n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name in names]
ns={'hashlib':hashlib,'json':json,'stat':stat,'IDENTITY_FIELDS':['device','inode','mode','nlink','size','mtime_ns','ctime_ns'],'READ_OBSERVATIONS':{}}
exec(compile(ast.Module(body=chosen,type_ignores=[]),str(SOURCE),'exec'),ns)
FIELDS=['st_dev','st_ino','st_mode','st_nlink','st_size','st_mtime_ns','st_ctime_ns']
BASE=[27,123,stat.S_IFREG|0o444,1,1,10,11];DIR=[27,122,stat.S_IFDIR|0o755,1,4096,7,8]
cases=[]
def execute(phase=None,field=None):
    versions={p:list(BASE)for p in ('before','open','descriptor_after','leaf_after')};dirs={'before':{'/fictional':list(DIR)},'after':{'/fictional':list(DIR)}}
    if phase=='ancestor_after':dirs['after']['/fictional'][field]+=1
    elif phase:versions[phase][field]+=1
    def st(row):return types.SimpleNamespace(**dict(zip(FIELDS,row)))
    class FakePath:
        n=0
        def lstat(self):self.n+=1;return st(versions['before'if self.n==1 else'leaf_after'])
        def __str__(self):return '/fictional/source.lean'
    class FakeOS:
        O_RDONLY=0;O_NOFOLLOW=131072
        fstats=0;reads=0
        def open(self,p,flags):assert flags==self.O_RDONLY|self.O_NOFOLLOW;return 17
        def fstat(self,fd):assert fd==17;self.fstats+=1;return st(versions['open'if self.fstats==1 else'descriptor_after'])
        def read(self,fd,n):assert fd==17 and 0<n<=2;self.reads+=1;return b'x'if self.reads==1 else b''
        def close(self,fd):assert fd==17
    visits=[]
    def ancestors(p):visits.append(None);return copy.deepcopy(dirs['before'if len(visits)==1 else'after'])
    ns.update(os=FakeOS(),ancestors=ancestors,READ_OBSERVATIONS={})
    return ns['read_leaf'](FakePath(),1,hashlib.sha256(b'x').hexdigest())
assert execute()[0]==b'x';cases.append({'case':'exact_fake_source_identity','passed':True})
for phase in ('open','descriptor_after','leaf_after','ancestor_after'):
    for i,name in enumerate(ns['IDENTITY_FIELDS']):
        try:execute(phase,i)
        except ns['IdentityMismatch']as error:
            d=error.details;assert set(d['changed_fields'])=={name};assert d['path']==('/fictional'if phase=='ancestor_after'else'/fictional/source.lean');assert d['kind']==('ancestor'if phase=='ancestor_after'else'leaf');assert d['observations']['leaf_before']==BASE
            cases.append({'phase':phase,'field':name,'refused_with_exact_diagnostic':True})
        else:raise AssertionError('identity change accepted')
print(json.dumps({'schema':'native_explicit_e7_capture_diagnostic_pure_fixtures_v3','source_sha256':hashlib.sha256(SOURCE.read_bytes()).hexdigest(),'cases':cases,'positive':1,'negative':28,'actual_source_leaf_or_descriptor_access':False,'capture_executed':False,'proof_acceptance':False,'runtime_acceptance':False,'full_port_complete':False},sort_keys=True))
