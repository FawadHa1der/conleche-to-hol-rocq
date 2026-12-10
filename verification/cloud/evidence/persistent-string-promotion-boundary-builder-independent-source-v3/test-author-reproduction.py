"""True-buffer source regression only; no actual binary/alias access, prepare, gate or jobs."""
import ast,copy,hashlib,json,math,re
from pathlib import Path,PurePosixPath
R=Path('/workspace/conleche-to-hol-rocq');E=R/'verification/cloud/evidence'
P=E/'persistent-string-promotion-boundary-builder-source-v3'
OLD=E/'persistent-string-promotion-boundary-builder-source-v2/materialize_boundary.py'
LEGACY=E/'launch-persistent-string-promotion-actual-v6.py'
RECOVERY=E/'persistent-string-promotion-recovery-gate-source-v8/recovery_operational_v8.py'
EXPECTED={str(P/'materialize_boundary.py'):'723bfaff98e69a26868b438e960b925df6a47ed51a9cb2a2d91befb5a963ab4f',
 str(OLD):'c0a124febe5343c087ab963fe3804a7c720226b9bbc939aad1f52aa576892d9b',
 str(LEGACY):'15c8c5b4d9881ca6c3dbc00edd88b71ef993608a48a97ad8e7101fb19a6afc42',
 str(RECOVERY):'bf174f0efc624744185db32f75a1abc375f6d8d6386eec45a5123e1ed75a4204'}
def sha(b):return hashlib.sha256(b).hexdigest()
raws={}
for p,h in EXPECTED.items():
 b=Path(p).read_bytes();assert len(b)<2**21 and sha(b)==h;raws[p]=b
ALIAS='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3'
CANON=ALIAS+'.12';PRODUCTION_SHA='fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'
DEFAULT=b'{"fixture":"canonical Python buffer",\n"actual_interpreter":false}\n'
names={'Memory','RetainedSnapshot','require','descriptor','digest','strict_json','encode','exact'}
def namespace(source):
 tree=ast.parse(source);nodes=[n for n in tree.body if isinstance(n,ast.Assign) or isinstance(n,(ast.FunctionDef,ast.ClassDef)) and n.name in names]
 scope={'Path':PurePosixPath,'hashlib':hashlib,'json':json,'math':math,'re':re}
 exec(compile(ast.Module(body=nodes,type_ignores=[]),'<selected pure adapter>','exec'),scope)
 assert scope['PYTHON']==CANON and scope['PYTHON_SHA']==PRODUCTION_SHA
 return scope
def fixture(data=DEFAULT,old=False):
 ns=namespace(raws[str(OLD)] if old else raws[str(P/'materialize_boundary.py')]);h=sha(data);ns['PYTHON_SHA']=h
 buffers={CANON:data}
 for i in range(6):buffers[str(R/'fictional'/('native-input-'+str(i)))]=('true-buffer-'+str(i)).encode()
 pins={p:sha(b) for p,b in buffers.items()};memory=ns['Memory'](pins,buffers);snapshot=ns['RetainedSnapshot'](memory)
 return ns,memory,snapshot,pins,buffers,h
cases=[]
def check(name,condition):assert condition,name;cases.append({'name':name,'kind':'positive'})
def refuse(name,fn):
 try:fn()
 except (ValueError,KeyError,TypeError,UnicodeDecodeError):pass
 else:raise AssertionError(name)
 cases.append({'name':name,'kind':'refusal'})
def invariant(m,p,b):return m.pins==p and m.buffers==b and ALIAS not in m.pins and ALIAS not in m.buffers and ALIAS not in m.inputs

ns,m,s,p,b,h=fixture();check('bind exact alias canonical pair',s.bind(ALIAS)==(PurePosixPath(ALIAS),PurePosixPath(CANON)))
check('alias bind is not lexical file observation',ALIAS not in s.files and CANON in m.files)
check('shared observation map retained',s.files is m.files)
check('bind leaves canonical authentication maps',invariant(m,p,b))
for label,fn,want in [
 ('read default',lambda s,h:s.read(ALIAS),DEFAULT),('read explicit digest',lambda s,h:s.read(ALIAS,h),DEFAULT),
 ('read retain false',lambda s,h:s.read(ALIAS,h,False),'digest'),('file default',lambda s,h:s.file(ALIAS),'digest'),
 ('file explicit digest',lambda s,h:s.file(ALIAS,h),'digest'),('strict json',lambda s,h:s.json(ALIAS,h),{'fixture':'canonical Python buffer','actual_interpreter':False}),
 ('LF lines',lambda s,h:list(s.lines(ALIAS)),DEFAULT.decode().splitlines(keepends=True))]:
 ns,m,s,p,b,h=fixture();check('alias '+label,fn(s,h)==(h if want=='digest' else want));check('lexical observation '+label,s.files[ALIAS]==h);check('unchanged canonical maps '+label,invariant(m,p,b))
ns,m,s,p,b,h=fixture();s.file(ALIAS);check('repeated alias reads retain same value',s.file(ALIAS,h)==h and s.read(ALIAS)==DEFAULT and s.bind(ALIAS)[1]==PurePosixPath(CANON))
ns,m,s,p,b,h=fixture();s.bind(ALIAS);check('canonical input ledger only',set(m.inputs)=={CANON} and m.inputs[CANON]==(h,None))

for label,operation in [
 ('bind',lambda s,h:s.bind(CANON)),('read',lambda s,h:s.read(CANON,h)),('read no retain',lambda s,h:s.read(CANON,h,False)),
 ('file',lambda s,h:s.file(CANON,h)),('json',lambda s,h:s.json(CANON,h)),('lines',lambda s,h:list(s.lines(CANON)))]:
 a=fixture();z=fixture(old=True);check('canonical V2 behavior conserved '+label,operation(a[2],a[5])==operation(z[2],z[5]) and a[1].files==z[1].files and a[1].inputs==z[1].inputs)

for method in ('read','file','json'):
 for bad in ('0'*64,False,0,b'x'):
  ns,m,s,p,b,h=fixture();refuse('wrong explicit expected '+method+' '+repr(bad),lambda:getattr(s,method)(ALIAS,bad));check('failed expected has no lexical observation '+method+' '+repr(bad),ALIAS not in s.files and invariant(m,p,b))
ns,m,s,p,b,h=fixture();refuse('wrong expected retain false',lambda:s.read(ALIAS,'0'*64,False))
operations={'bind':lambda s:s.bind(ALIAS),'read':lambda s:s.read(ALIAS),'read-no-retain':lambda s:s.read(ALIAS,retain=False),
 'file':lambda s:s.file(ALIAS),'json':lambda s:s.json(ALIAS),'lines':lambda s:list(s.lines(ALIAS))}
for name,operation in operations.items():
 ns,m,s,p,b,h=fixture();m.buffers[CANON]=b'changed after constructor'
 refuse('rehashed canonical buffer '+name,lambda:operation(s));check('corrupt buffer has no alias observation '+name,ALIAS not in s.files)
 ns,m,s,p,b,h=fixture();m.pins.pop(CANON)
 refuse('canonical pin missing '+name,lambda:operation(s))
 ns,m,s,p,b,h=fixture();m.pins[CANON]='b'*64
 refuse('canonical pin conflict '+name,lambda:operation(s))
for bad in (bytearray(DEFAULT),'not bytes',None):
 ns,m,s,p,b,h=fixture();m.buffers[CANON]=bad;refuse('canonical buffer type '+type(bad).__name__,lambda:s.file(ALIAS))
for name in ('read','file','json','lines'):
 ns,m,s,p,b,h=fixture();s.file(ALIAS);s.files[ALIAS]='0'*64
 refuse('conflicting lexical observation '+name,lambda:getattr(s,name)(ALIAS) if name!='lines' else list(s.lines(ALIAS)))
for other in (ALIAS+'/',ALIAS+'x',ALIAS.replace('python3','python'),ALIAS+'.11',ALIAS+'/../python3',ALIAS+'\x00',ALIAS.replace('/bin/','/bin//')):
 for name in ('bind','read','file','json','lines'):
  ns,m,s,p,b,h=fixture();refuse('no implicit alias '+repr(other)+' '+name,lambda:getattr(s,name)(other) if name!='lines' else list(s.lines(other)))
ns,m,s,p,b,h=fixture();other=str(R/'fictional/python3');data=b'independent declared repository file';m2=ns['Memory']({other:sha(data)},{other:data});s2=ns['RetainedSnapshot'](m2)
check('same basename in repository is not alias',s2.read(other)==data and s2.bind(other)==(PurePosixPath(other),PurePosixPath(other)) and ALIAS not in s2.files)

for name,operation in {
 'descriptor':lambda ns,m,h:ns['descriptor']({'path':ALIAS,'sha256':h}),
 'constructor':lambda ns,m,h:ns['Memory']({ALIAS:h},{ALIAS:DEFAULT}),
 'raw':lambda ns,m,h:m.raw({'path':ALIAS,'sha256':h}),
 'bind':lambda ns,m,h:m.bind(ALIAS,h),
 'read':lambda ns,m,h:m.read(ALIAS,h),
 'read no expected':lambda ns,m,h:m.read(ALIAS),
 'file':lambda ns,m,h:m.file(ALIAS,h),
 'json':lambda ns,m,h:m.json(ALIAS,h),
 'lines':lambda ns,m,h:list(m.lines(ALIAS)),
 'map':lambda ns,m,h:m.map({ALIAS:h}),
}.items():
 ns,m,s,p,b,h=fixture();s.file(ALIAS);refuse('direct Memory domain still refuses '+name,lambda:operation(ns,m,h));check('direct refusal leaves root pins '+name,invariant(m,p,b))

rt=ast.parse(raws[str(RECOVERY)]);rnames={'need','exact','ref','Inputs'}
rnodes=[n for n in rt.body if isinstance(n,(ast.FunctionDef,ast.ClassDef)) and n.name in rnames]
assert {n.name for n in rnodes}==rnames
def inputs(ns,m,s,h,pins=None):
 scope={'Path':PurePosixPath,'re':re,'hashlib':hashlib,'ROOT':str(R),'PYTHON':CANON,'PYTHON_SHA':h}
 exec(compile(ast.Module(body=rnodes,type_ignores=[]),'<unchanged V8 Inputs>','exec'),scope)
 return scope['Inputs'](s,m,m.pins if pins is None else pins,ns['strict_json'])
ns,m,s,p,b,h=fixture();s.file(ALIAS);i=inputs(ns,m,s,h);i.all();check('unchanged V8 Inputs accepts only canonical map',set(i.buffers)==set(p) and ALIAS not in i.buffers and invariant(m,p,b))
ns,m,s,p,b,h=fixture();refuse('unchanged V8 Inputs constructor refuses alias',lambda:inputs(ns,m,s,h,{ALIAS:h}))
for name,operation in {'raw':lambda i,h:i.raw({'path':ALIAS,'sha256':h}),'file':lambda i,h:i.file(ALIAS,h),'json':lambda i,h:i.json(ALIAS,h),'lines':lambda i,h:list(i.lines(ALIAS))}.items():
 ns,m,s,p,b,h=fixture();i=inputs(ns,m,s,h);refuse('unchanged V8 Inputs access refuses '+name,lambda:operation(i,h))

lt=ast.parse(raws[str(LEGACY)]);lf=next(n for n in lt.body if isinstance(n,ast.FunctionDef) and n.name=='legacy_predecessors')
loop=next(n for n in lf.body if isinstance(n,ast.For) and ast.unparse(n.iter)=="native['command_inputs_sha256'].items()")
assert loop.lineno==338 and loop.body[0].lineno==339
ns,m,s,p,b,h=fixture();scope={'snapshot':s,'native':{'command_inputs_sha256':{ALIAS:h,**{k:v for k,v in p.items() if k!=CANON}}},'inputs':{}}
exec(compile(ast.Module(body=[loop],type_ignores=[]),'<exact unchanged V6 callsite>','exec'),scope)
check('exact V6 loop produces canonical receipt input map',scope['inputs']==p and ALIAS not in scope['inputs'])
check('V6 callsite preserves lexical snapshot observation',s.files[ALIAS]==h and invariant(m,p,b))
ns,m,s,p,b,h=fixture(old=True);scope={'snapshot':s,'native':{'command_inputs_sha256':{ALIAS:h}},'inputs':{}}
refuse('preserved V2 still refuses exact callsite',lambda:exec(compile(ast.Module(body=[loop],type_ignores=[]),'<unchanged failing V2 callsite>','exec'),scope))

for data,want in [(b'a\rb\nc\r\nd',['a\rb\n','c\r\n','d']),(b'',[]),('caf\u00e9\nlast'.encode(),['caf\u00e9\n','last'])]:
 ns,m,s,p,b,h=fixture(data);check('exact LF-only retained byte slicing '+repr(data),list(s.lines(ALIAS))==want and s.files[ALIAS]==h)
for data in (b'{"x":1,"x":2}',b'{"n":NaN}',b'{"n":1e9999}',b'\xff'):
 ns,m,s,p,b,h=fixture(data);refuse('alias json stays strict '+repr(data),lambda:s.json(ALIAS))
ns,m,s,p,b,h=fixture(b'first\n\xff');it=s.lines(ALIAS);check('retained alias lines authenticate before yielding',next(it)=='first\n' and s.files[ALIAS]==h);refuse('retained invalid UTF8 still refuses',lambda:list(it))

oldtree=ast.parse(raws[str(OLD)]);newtree=ast.parse(raws[str(P/'materialize_boundary.py')])
norm=lambda t:[ast.dump(n,include_attributes=False) for n in t.body if not(isinstance(n,ast.ClassDef) and n.name=='RetainedSnapshot')]
check('all nonadapter module AST conserved',norm(oldtree)==norm(newtree))
for p,h in EXPECTED.items():assert sha(Path(p).read_bytes())==h
result={'schema':'persistent_string_promotion_v3_true_buffer_alias_regressions_v1','source':{'path':str(P/'materialize_boundary.py'),'sha256':EXPECTED[str(P/'materialize_boundary.py')]},
 'cases':cases,'counts':{k:sum(r['kind']==k for r in cases) for k in ('positive','refusal')},'total':len(cases),'checked_source_files':EXPECTED,
 'only_fictional_buffers':True,'production_PYTHON_SHA_verified_before_fixture_rebinding':True,'exact_V6_loop_executed':True,
 'unchanged_V8_Inputs_predicates_executed':True,'full_V6_V8_or_prepare_executed':False,'gate_issued':False,
 'actual_binary_or_alias_opened':False,'physical_identity_observed':False,'proof_acceptance':False,'full_port_complete':False}
with (Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-builder-independent-source-v3/author-reproduction-results.json')).open('x') as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({k:result[k] for k in ('counts','total','only_fictional_buffers','full_V6_V8_or_prepare_executed','proof_acceptance','full_port_complete')},sort_keys=True))
