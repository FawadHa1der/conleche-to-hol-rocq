"""Source-only V4 lexical-view and exact V9 closure prototypes; no prepare/gate/runtime execution."""
import ast,hashlib,json,math,re
from pathlib import Path,PurePosixPath
R=Path('/workspace/conleche-to-hol-rocq');E=R/'verification/cloud/evidence'
P=E/'persistent-string-promotion-boundary-builder-source-v4'
BASE=E/'persistent-string-promotion-boundary-builder-source-v3/materialize_boundary.py'
OUTER9=E/'launch-persistent-string-promotion-actual-v9.py';OUTER8=E/'launch-persistent-string-promotion-actual-v8.py'
HELPER=E/'persistent-string-promotion-recovery-gate-source-v9/observed_input_closure.py'
LEGACY=E/'launch-persistent-string-promotion-actual-v6.py'
PINS={str(BASE):'723bfaff98e69a26868b438e960b925df6a47ed51a9cb2a2d91befb5a963ab4f',
 str(OUTER9):'c56b5ef1ceab031936659f1c95c5d086150a3127f5d7303032e373a3fcfa9a6f',
 str(OUTER8):'8618c9df51015b1215d8d374a443c88be3937d981ea8123d6562c7b98ecffcc1',
 str(HELPER):'912b12de6cd7595fb7b3c96dadee84cb2991206c6abceb1e3b986e59732ae9d9',
 str(LEGACY):'15c8c5b4d9881ca6c3dbc00edd88b71ef993608a48a97ad8e7101fb19a6afc42'}
def sha(b):return hashlib.sha256(b).hexdigest()
raw={}
for p,h in PINS.items():
 b=Path(p).read_bytes();assert len(b)<2**21 and sha(b)==h;raw[p]=b
adapter=(P/'retained-snapshot-v4.py.txt').read_bytes();access=(P/'prepared-snapshot-access.py.txt').read_bytes()
ALIAS='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3';CANON=ALIAS+'.12'
REAL_SHA='fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'
GATE=str(E/'persistent-string-promotion-boundary-bindings-v9/root-one-shot-gate.json')
DATA=b'{"fictional":true,\n"actual_python":false}\n'
names={'Memory','RetainedSnapshot','require','descriptor','digest','strict_json','encode','exact'}
tree=ast.parse(raw[str(BASE)]);base_nodes=[n for n in tree.body if isinstance(n,ast.Assign) or isinstance(n,(ast.ClassDef,ast.FunctionDef)) and n.name in names]
helper_names={'V9_PYTHON_ALIAS','V9_PYTHON_CANONICAL','V9_PYTHON_SHA'}
def closure_nodes(data):
 return [n for n in ast.parse(data).body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id in helper_names or isinstance(n,ast.FunctionDef) and n.name=='v9_validate_observed_input_closure']
assert [ast.dump(n,include_attributes=False) for n in closure_nodes(raw[str(HELPER)])]==[ast.dump(n,include_attributes=False) for n in closure_nodes(raw[str(OUTER9)])]
old_function=next(n for n in ast.parse(raw[str(OUTER8)]).body if isinstance(n,ast.FunctionDef) and n.name=='preflight_v7')
old_loop=next(n for n in old_function.body if isinstance(n,ast.For) and ast.unparse(n.iter)=='snapshot.files.items()')
lf=next(n for n in ast.parse(raw[str(LEGACY)]).body if isinstance(n,ast.FunctionDef) and n.name=='legacy_predecessors')
legacy_loop=next(n for n in lf.body if isinstance(n,ast.For) and ast.unparse(n.iter)=="native['command_inputs_sha256'].items()")
def fixture(data=DATA,old=False):
 ns={'Path':PurePosixPath,'hashlib':hashlib,'json':json,'math':math,'re':re}
 exec(compile(ast.Module(body=base_nodes,type_ignores=[]),'<V3 unchanged pure primitives>','exec'),ns)
 assert ns['PYTHON']==CANON and ns['PYTHON_SHA']==REAL_SHA
 if not old:exec(compile(adapter,'<V4 adapter prototype>','exec'),ns)
 exec(compile(access,'<V4 private view prototype>','exec'),ns)
 h=sha(data);ns['PYTHON_SHA']=h
 buffers={CANON:data,**{str(R/'fictional'/('native-'+str(i))):('fixture-'+str(i)).encode() for i in range(6)}}
 pins={p:sha(b) for p,b in buffers.items()};memory=ns['Memory'](pins,buffers);snapshot=ns['RetainedSnapshot'](memory)
 hs={'Path':PurePosixPath,'require':ns['require']}
 exec(compile(ast.Module(body=closure_nodes(raw[str(OUTER9)]),type_ignores=[]),'<exact V9 shared closure>','exec'),hs)
 assert hs['V9_PYTHON_ALIAS']==ALIAS and hs['V9_PYTHON_CANONICAL']==CANON and hs['V9_PYTHON_SHA']==REAL_SHA
 hs['V9_PYTHON_SHA']=h
 return ns,memory,snapshot,pins,buffers,h,hs
def close(f,pins=None,view=None):return f[6]['v9_validate_observed_input_closure'](f[2] if view is None else view,GATE,f[3] if pins is None else pins)
def seed(f):f[2].file(CANON,f[5]);f[2].file(ALIAS,f[5]);return f
def carry(f):
 ns,m,s,p,b,h,hs=seed(f);m._prepared_snapshot=s;m._prepared_snapshot_identity=(s,s.files);m._prepared_snapshot_observations=dict(s.files);return f
cases=[]
def check(name,condition):assert condition,name;cases.append({'name':name,'kind':'positive'})
def refuse(name,fn):
 try:fn()
 except (ValueError,KeyError,TypeError,UnicodeDecodeError):pass
 else:raise AssertionError(name)
 cases.append({'name':name,'kind':'refusal'})

f=fixture();f[1].file(CANON,f[5]);check('Memory authentication does not prepopulate lexical view',f[2].files=={} and f[2].files is not f[1].files)
for p in (CANON,ALIAS):
 f=fixture();bound=f[2].bind(p);check('bind correct labels '+p,bound==(PurePosixPath(p),PurePosixPath(CANON)));check('bind does not observe lexical files '+p,f[2].files=={})
 f[1].buffers[CANON]=b'changed';refuse('bind rehashes current retained bytes '+p,lambda:f[2].bind(p))
f=fixture();f[2].file(ALIAS);check('alias read only records alias',f[2].files=={ALIAS:f[5]} and CANON in f[1].files);refuse('canonical Memory observation is insufficient',lambda:close(f))
f=seed(fixture());check('explicit canonical and alias view passes exact V9 closure',close(f) is None)
f=fixture(old=True);f[2].file(ALIAS);check('V3 shared map masks missing explicit canonical read',CANON in f[2].files and close(f) is None)
f=seed(fixture());old_scope={'snapshot':f[2],'canonical':PurePosixPath(GATE),'gate':{'input_refs':f[3]},'require':f[0]['require']}
refuse('exact old V8 lexical predicate refuses valid known alias',lambda:exec(compile(ast.Module(body=[old_loop],type_ignores=[]),'<unchanged V8 closure>','exec'),old_scope))
f=fixture();f[2].file(CANON,f[5]);scope={'snapshot':f[2],'native':{'command_inputs_sha256':{ALIAS:f[5],**{p:h for p,h in f[3].items() if p!=CANON}}},'inputs':{}}
exec(compile(ast.Module(body=[legacy_loop],type_ignores=[]),'<exact full V6 native input loop>','exec'),scope)
check('exact V6 loop produces canonical map with lexical alias observation',scope['inputs']==f[3] and ALIAS in f[2].files and close(f) is None)
check('all canonical authentication domains stay unchanged',f[1].pins==f[3] and f[1].buffers==f[4] and ALIAS not in f[1].inputs and ALIAS not in f[1].files)

for label,fn,want in [('read',lambda s,h:s.read(ALIAS,h),DATA),('no retain',lambda s,h:s.read(ALIAS,h,False),'digest'),
 ('file',lambda s,h:s.file(ALIAS,h),'digest'),('json',lambda s,h:s.json(ALIAS,h),{'fictional':True,'actual_python':False})]:
 f=fixture();check('accessor '+label,fn(f[2],f[5])==(f[5] if want=='digest' else want));check('accessor lexical-only '+label,f[2].files=={ALIAS:f[5]})
 f=fixture();refuse('wrong expected '+label,lambda:fn(f[2],'0'*64));check('failed expected records nothing '+label,f[2].files=={})
for data,want in [(b'a\rb\nc\r\nd',['a\rb\n','c\r\n','d']),(b'',[]),('caf\u00e9\n'.encode(),['caf\u00e9\n'])]:
 f=fixture(data);it=f[2].lines(ALIAS);check('unstarted lines not observed '+repr(data),f[2].files=={});check('LF bytes and exhaustion observation '+repr(data),list(it)==want and f[2].files=={ALIAS:f[5]})
f=fixture(b'first\nsecond\n');it=f[2].lines(ALIAS);check('partial lines yields without completed observation',next(it)=='first\n' and f[2].files=={});it.close();check('closed partial stream is not observed',f[2].files=={})
f=fixture(b'first\n\xff');it=f[2].lines(ALIAS);next(it);refuse('UTF8 line failure preserved',lambda:list(it));check('UTF8 failure not recorded complete',f[2].files=={})
f=fixture();a=f[2];b=f[0]['RetainedSnapshot'](f[1]);a.file(ALIAS);check('two snapshots keep independent lexical views',a.files=={ALIAS:f[5]} and b.files=={} and a.files is not b.files)

class View:
 def __init__(self,files,resolved=None,lexical=None):self.files=dict(files);self.resolved=resolved or {};self.lexical=lexical or {};self.calls=[]
 def bind(self,p):self.calls.append(p);return PurePosixPath(self.lexical.get(p,p)),PurePosixPath(self.resolved.get(p,p))
for name,change in {
 'missing canonical observation':lambda f:f[2].files.pop(CANON),
 'wrong canonical observed hash':lambda f:f[2].files.__setitem__(CANON,'0'*64),
 'wrong alias observed hash':lambda f:f[2].files.__setitem__(ALIAS,'0'*64),
}.items():
 f=seed(fixture());change(f);refuse(name,lambda:close(f))
for name,change in {'canonical gate pin missing':lambda p:p.pop(CANON),'canonical gate pin wrong':lambda p:p.__setitem__(CANON,'0'*64),'alias entry in gate map':lambda p:p.__setitem__(ALIAS,'0'*64)}.items():
 f=seed(fixture());pins=dict(f[3]);change(pins);refuse(name,lambda:close(f,pins))
f=seed(fixture());v=View(f[2].files,{ALIAS:CANON+'.bad'});refuse('wrong known-alias resolution',lambda:close(f,view=v))
f=seed(fixture());v=View(f[2].files,{ALIAS:CANON},{CANON:CANON+'.bad'});refuse('wrong lexical binding result',lambda:close(f,view=v))
f=fixture();other=str(R/'fictional/native-0');v=View({other:f[3][other]},{other:str(R/'fictional/target')});refuse('unknown physical alias rejects',lambda:close(f,view=v))
f=fixture();other=str(R/'fictional/native-0');v=View({other:'0'*64});refuse('unknown canonical digest rejects',lambda:close(f,view=v))
f=seed(fixture());v=View({**f[2].files,GATE:'self-not-pinned'},{ALIAS:CANON});check('existing gate-file exception preserved',close(f,view=v) is None and GATE not in v.calls)
for bad in ('relative','/workspace/../bad','/workspace//bad'):
 f=fixture();v=View({bad:'0'*64});refuse('noncanonical observed label '+bad,lambda:close(f,view=v))

f=carry(fixture());check('exact carried snapshot retrieved',f[0]['prepared_snapshot'](f[1]) is f[2])
for name,change in {
 'view replaced':lambda f:setattr(f[1],'_prepared_snapshot',f[0]['RetainedSnapshot'](f[1])),
 'live files dict replaced':lambda f:setattr(f[2],'files',dict(f[2].files)),
 'canonical observation omitted':lambda f:f[2].files.pop(CANON),
 'alias observation omitted':lambda f:f[2].files.pop(ALIAS),
 'saved copy replaced by live view':lambda f:setattr(f[1],'_prepared_snapshot_observations',f[2].files),
 'saved copy replaced by authentication map':lambda f:setattr(f[1],'_prepared_snapshot_observations',f[1].files),
 'identity anchor omitted':lambda f:delattr(f[1],'_prepared_snapshot_identity'),
 'identity anchor not tuple':lambda f:setattr(f[1],'_prepared_snapshot_identity',[f[2],f[2].files]),
 'saved observation copy omitted':lambda f:delattr(f[1],'_prepared_snapshot_observations'),
 'snapshot points at other Memory':lambda f:setattr(f[2],'memory',object()),
 'view silently shares Memory files':lambda f:setattr(f[2],'files',f[1].files),
}.items():
 f=carry(fixture());change(f);refuse('private carry '+name,lambda:f[0]['prepared_snapshot'](f[1]))
f=carry(fixture());other=str(R/'fictional/native-0');f[2].file(other);refuse('completed view cannot silently add observations before retrieval',lambda:f[0]['prepared_snapshot'](f[1]))
f=carry(fixture());other=str(R/'fictional/native-0');f[2].file(other);f[1]._prepared_snapshot_observations=dict(f[2].files)
old_access=(P/'draft01/prepared-snapshot-access.py.txt').read_bytes();scope=dict(f[0]);exec(compile(old_access,'<preserved getter draft>','exec'),scope)
f[1]._prepared_snapshot_observations=f[2].files;f[2].files.pop(other)
check('preserved draft shared-copy omission witness',scope['prepared_snapshot'](f[1]) is f[2]);refuse('corrected getter refuses same shared-copy witness',lambda:f[0]['prepared_snapshot'](f[1]))

for label,fn in {'descriptor':lambda f:f[0]['descriptor']({'path':ALIAS,'sha256':f[5]}),'raw':lambda f:f[1].raw({'path':ALIAS,'sha256':f[5]}),'bind':lambda f:f[1].bind(ALIAS,f[5]),'file':lambda f:f[1].file(ALIAS,f[5])}.items():
 f=seed(fixture());refuse('Memory remains canonical '+label,lambda:fn(f))
for p,h in PINS.items():assert sha(Path(p).read_bytes())==h
result={'schema':'persistent_string_promotion_v4_lexical_observation_prototypes_v1','cases':cases,
 'counts':{k:sum(r['kind']==k for r in cases) for k in ('positive','refusal')},'total':len(cases),
 'source_pins':PINS,'adapter_sha256':sha(adapter),'private_getter_sha256':sha(access),
 'exact_V9_outer_closure_selected':True,'exact_V8_old_closure_refusal_reproduced':True,'exact_V6_input_loop_executed':True,
 'source_resolution_doubles_explicit':True,'only_fictional_true_hash_buffers':True,'fixture_only_PYTHON_SHA_and_V9_PYTHON_SHA_rebound':True,
 'full_prepare_or_materialize_executed':False,'actual_alias_binary_inputs_or_gate_read':False,'physical_identity_observed':False,
 'proof_acceptance':False,'full_port_complete':False}
with Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-builder-independent-source-v4/observation-prototype-reproduction-results.json').open('x') as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({k:result[k] for k in ('counts','total','only_fictional_true_hash_buffers','full_prepare_or_materialize_executed','proof_acceptance','full_port_complete')},sort_keys=True))
