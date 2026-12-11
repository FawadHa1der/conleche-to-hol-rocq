"""Source-only planner tests; fictional maps and refusal of the real pending configuration."""
import ast,copy,hashlib,json
from pathlib import Path
D=Path(__file__).parent;R=Path('/workspace/conleche-to-hol-rocq')
p=D/'planner.draft03.py';raw=p.read_bytes();ns={'__name__':'_held_planner_test','__file__':str(p)}
exec(compile(raw,str(p),'exec',dont_inherit=True,optimize=0),ns)
checks=[]
def check(name,f):
 assert f() is True,name;checks.append(name)
def reject(name,f):
 try:f()
 except(ValueError,KeyError,TypeError):checks.append(name);return
 raise AssertionError('accepted '+name)
h='1'*64;other='2'*64;base='/fictional/source-only'
def merged_success():
 pins={};origins={}
 ns['_merge'](pins,origins,{base+'/a':h},'A',set())
 ns['_merge'](pins,origins,{base+'/a':h,base+'/b':other},'B',set())
 return pins=={base+'/a':h,base+'/b':other}and origins[base+'/a']==['A','B']and origins[base+'/b']==['B']
check('identical-pair union preserves all origins',merged_success)
reject('path/hash conflict',lambda:ns['_merge']({base+'/a':h},{},{base+'/a':other},'B',set()))
reject('represented obligation cannot become physical',lambda:ns['_merge']({},{},{base+'/a':h},'B',{base+'/a'}))
reject('future self-cycle path cannot enter selection',lambda:ns['_merge']({},{},{base+'/future':h},'B',{base+'/future'}))
for label,pth in [('relative','a'),('parent',base+'/../escape'),('dot',base+'/./a'),('double slash',base+'//a'),('NUL',base+'\x00a'),('backslash',base+'\\a')]:
 reject('canonical path '+label,lambda pth=pth:ns['_descriptor']({'path':pth,'sha256':h}))
for bad in (None,True,1,'a'*63,'A'*64):
 reject('digest primitive '+repr(bad),lambda bad=bad:ns['_descriptor']({'path':base+'/a','sha256':bad}))
reject('extra descriptor key',lambda:ns['_descriptor']({'path':base+'/a','sha256':h,'extra':False}))
reject('duplicate JSON key',lambda:ns['_json'](b'{"a":1,"a":2}'))
reject('nonfinite JSON',lambda:ns['_json'](b'{"a":NaN}'))
check('type-strict JSON comparison',lambda:ns['_same']({'a':True},{'a':1})is False)
for token in ('1e999','-1e999'):
 reject('overflow finite JSON '+token,lambda token=token:ns['_json'](('{"n":'+token+'}').encode()))
check('ordinary finite JSON float',lambda:ns['_json'](b'{"n":1.25}')=={'n':1.25})
proposal=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-v13-root-path-proposal-v1/paths.json')
paths=json.loads(proposal.read_bytes())['paths'];blocked=ns['_initial_forbidden'](set(),paths)
for role,keys in {'capture':('SELF','REQUEST','RUNNER_REVIEW','BINDING'),'boundary':('SELF','CAPSULE','ROOT_REVIEW','REPORT','GATE','ROOT_PREPARATION_ACCEPTANCE'),'writer':('SELF','REQUEST','ROOT_REVIEW','PREPARATION_ACCEPTANCE','BOUNDARY_ACCEPTANCE','BOUNDARY_COLLECTION')}.items():
 for key in keys:reject('future concrete '+role+'.'+key,lambda role=role,key=key:ns['_merge']({},{},{paths[role][key]:h},'fictional',blocked))
for directory in (paths['capture']['ATTEMPT'],paths['capture']['DEST'],paths['boundary']['HERE'],paths['boundary']['OUT'],paths['writer']['ATTEMPT'],str(Path(paths['writer']['SELF']).parent)):
 reject('future directory descendant '+directory,lambda directory=directory:ns['_merge']({},{},{directory+'/fictional-new-file.json':h},'fictional',blocked))
def static_allowed():
 pins={};origins={};p='/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-final-absence-source-v7/collector.py'
 ns['_merge'](pins,origins,{p:h},'fictional-static',blocked)
 return pins=={p:h}
check('static generic collector remains outside future path exclusions',static_allowed)
for role in ('capture','writer'):
 directory=str(Path(paths[role]['SELF']).parent)
 reject('future source directory itself '+role,lambda directory=directory:ns['_merge']({},{},{directory:h},'fictional',blocked))

valid={'source_review_passed':True,'blocking_findings':[],'checked_files':{base+'/a':h},'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
check('finite explicitly named clearance map',lambda:ns['_clearance'](valid)=={base+'/a':h})
for field in ('source_review_passed','proof_acceptance','full_port_complete','execution_authorization'):
 v=copy.deepcopy(valid);v[field]=not v[field]
 reject('source authority '+field,lambda v=v:ns['_clearance'](v))
v=copy.deepcopy(valid);v['blocking_findings']=['fictional blocker'];reject('source blockers',lambda:ns['_clearance'](v))
cap={base+'/'+str(i):h for i in range(16384)}
reject('history slot reserved at path cap',lambda:ns['_merge']({},{},cap,'cap',set()))
template=ns['TEMPLATE'];traw=Path(template['path']).read_bytes();assert hashlib.sha256(traw).hexdigest()==template['sha256']
pending=json.loads(traw);buffers={template['path']:traw}
reject('all unresolved static slots refuse real pending configuration before closure',lambda:ns['derive_declared_selection'](pending,buffers))
v=copy.deepcopy(pending);v['extra']=False;reject('closed configuration',lambda:ns['derive_declared_selection'](v,buffers))
v=copy.deepcopy(pending);v['history']['jobs']=12;reject('frozen13-job contract cannot change',lambda:ns['derive_declared_selection'](v,buffers))
v=copy.deepcopy(pending);v['limits']['files']=32768;reject('fixed finite limits cannot change',lambda:ns['derive_declared_selection'](v,buffers))
reject('template SHA authentication',lambda:ns['derive_declared_selection'](pending,{template['path']:traw+b' '}))
reject('immutable metadata bytes',lambda:ns['derive_declared_selection'](pending,{template['path']:bytearray(traw)}))
v=copy.deepcopy(pending);v['pending_pre_selection_descriptors'].pop(next(iter(v['pending_pre_selection_descriptors'])));reject('all six static slots required',lambda:ns['derive_declared_selection'](v,buffers))
v=copy.deepcopy(pending);v['pending_pre_selection_descriptors']={k:{'path':base+'/'+k,'sha256':h}for k in v['pending_pre_selection_descriptors']};reject('resolved strings never substitute for missing authenticated source buffers',lambda:ns['derive_declared_selection'](v,buffers))
tree=ast.parse(raw)
for n in ast.walk(tree):
 if isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute):assert n.func.attr not in ('read_bytes','read_text','stat','lstat','open','create_owner','make_provider','prepare','materialize','summary','accounting')
 if isinstance(n,ast.Call)and isinstance(n.func,ast.Name):assert n.func.id not in ('open','exec','eval','compile','__import__')
checks.append('planner AST has no filesystem/stat/provider/operational calls')
report={'schema':'promotion_v13_held_selection_planner_author_source_checks_v1','planner':{'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()},'template':template,'check_count':len(checks),'checks':checks,'fictional_private_map_tests_only':True,'public_pending_configuration_refusal_tested':True,'positive_resolved_real_selection_derived':False,'physical_payload_reads_or_stats':False,'concrete_runtime_binding_emitted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(D/'source-checks-v3.json').open('x')as f:json.dump(report,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'check_count':len(checks),'all_passed':True,'concrete_selection_emitted':False,'full_port_complete':False}))
