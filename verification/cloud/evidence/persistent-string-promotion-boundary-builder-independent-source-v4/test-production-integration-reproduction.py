"""Source and fictional byte tests only; never call complete prepare/materialize."""
import ast,copy,datetime,hashlib,json,math,re,sys
from pathlib import Path,PurePosixPath
R=Path('/workspace/conleche-to-hol-rocq');E=R/'verification/cloud/evidence'
P=E/'persistent-string-promotion-boundary-builder-source-v4';BASE=E/'persistent-string-promotion-boundary-builder-source-v3/materialize_boundary.py'
SOURCE=P/'materialize_boundary.py'
def sha(b):return hashlib.sha256(b).hexdigest()
assert len(sys.argv)==2 and re.fullmatch('[0-9a-f]{64}',sys.argv[1])
raw=SOURCE.read_bytes();old=BASE.read_bytes();assert sha(raw)==sys.argv[1] and sha(old)=='723bfaff98e69a26868b438e960b925df6a47ed51a9cb2a2d91befb5a963ab4f'
t=ast.parse(raw);ot=ast.parse(old);dump=lambda n:ast.dump(n,include_attributes=False)
defs=lambda tree:{n.name:n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
d,od=defs(t),defs(ot);cases=[]
def check(name,value):assert value,name;cases.append({'name':name,'kind':'positive'})
def refuse(name,fn):
 try:fn()
 except (ValueError,KeyError,TypeError):pass
 else:raise AssertionError(name)
 cases.append({'name':name,'kind':'refusal'})
changed={'RetainedSnapshot','retained_pure_functions','source_closure','prepare','materialize'}
check('only planned definitions changed',{n for n in od if dump(od[n])!=dump(d[n])}==changed)
check('only private getter added',set(d)-set(od)=={'prepared_snapshot'})
for name in od.keys()-changed:check('unchanged full definition '+name,dump(d[name])==dump(od[name]))
for name,kind,file in [('RetainedSnapshot',ast.ClassDef,'retained-snapshot-v4.py.txt'),('prepared_snapshot',ast.FunctionDef,'prepared-snapshot-access.py.txt')]:
 check('production exact reviewed '+name,dump(d[name])==dump(next(n for n in ast.parse((P/file).read_bytes()).body if isinstance(n,kind))))
names={'require','exact','encode','digest','ref','descriptor','strict_json','Memory','RetainedSnapshot','prepared_snapshot','retained_pure_functions'}
nodes=[n for n in t.body if isinstance(n,ast.Assign) or isinstance(n,(ast.FunctionDef,ast.ClassDef)) and n.name in names]
def namespace():
 s={'Path':PurePosixPath,'datetime':datetime,'hashlib':hashlib,'json':json,'math':math,'re':re,'ast':ast}
 exec(compile(ast.Module(body=nodes,type_ignores=[]),'<exact V4 pure source subset>','exec'),s);return s
ns=namespace();check('unchanged binding field count',len(ns['BINDING_KEYS'])==17)
check('new exclusive output path',ns['OUTPUT']==str(E/'persistent-string-promotion-boundary-bindings-v9'))
check('history and gate inherit exclusive output',ns['HISTORY_PATH']==ns['OUTPUT']+'/post-disposition-history.json' and ns['GATE_PATH']==ns['OUTPUT']+'/root-one-shot-gate.json')
for name in ('descriptor','Memory'):check('canonical domain exact '+name,dump(d[name])==dump(od[name]))
def assigned(tree,name):return next(n.value for n in tree.body if isinstance(n,ast.Assign) and any(isinstance(x,ast.Name) and x.id==name for x in n.targets))
for name in ('BINDING_KEYS','FALSE','PYTHON','PYTHON_SHA','ROOT','CLOUD','E','HISTORY_PATH','GATE_PATH'):check('unchanged constant expression '+name,dump(assigned(t,name))==dump(assigned(ot,name)))
check('imports unchanged',[dump(n) for n in t.body if isinstance(n,(ast.Import,ast.ImportFrom))]==[dump(n) for n in ot.body if isinstance(n,(ast.Import,ast.ImportFrom))])
calls=lambda fn:[ast.unparse(n) for n in ast.walk(fn) if isinstance(n,ast.Call)]
prep=ast.unparse(d['prepare']);mat=ast.unparse(d['materialize'])
check('prepare explicit canonical read before modules',prep.index('snapshot.file(PYTHON, PYTHON_SHA)')<prep.index('checked = modules(memory)'))
check('single prepare observation-view constructor',calls(d['prepare']).count('RetainedSnapshot(memory)')==1)
check('explicit authenticated preimport reads before full legacy',prep.index('tuple(memory.inputs.items())')<prep.index("legacy['verify_recipe'](snapshot, base)"))
check('no Memory files auto-population','self.files = {}' in ast.unparse(d['RetainedSnapshot']) and 'self.files = memory.files' not in ast.unparse(d['RetainedSnapshot']))
check('closure between full legacy and Inputs',prep.index("previous = legacy['predecessors'](snapshot, base)")<prep.index("legacy['v9_validate_observed_input_closure'](snapshot, GATE_PATH, memory.pins)")<prep.index("inputs = h['Inputs']("))
for expression in ["legacy['verify_recipe'](snapshot, base)","legacy['predecessors'](snapshot, base)","h['Inputs'](snapshot, memory, memory.pins, checked['post']['strict_json'])",'inputs.all()',"h['source_reviews'](inputs)","h['bundle_checks'](inputs, binding['auditor_bundle'], checked, legacy, previous)","h['later_history'](memory, history_ref, context, legacy, checked['post']['strict_json'])",'bind_audit_outputs(binding, memory, history, checked, legacy)','archive_bytes(binding, memory)']:
 check('full preparation call retained '+expression,expression in calls(d['prepare']) and expression in calls(od['prepare']))
check('completed observation copy is distinct by construction','memory._prepared_snapshot_observations = dict(snapshot.files)' in prep)
check('getter called after full completion before return',prep.index('prepared_snapshot(memory)')>prep.index('archive_bytes(binding, memory)') and prep.index('prepared_snapshot(memory)')<prep.index('return (result, memory, checked, legacy, plan, base, previous)'))
returns=lambda fn:[dump(n) for n in ast.walk(fn) if isinstance(n,ast.Return)]
check('exact seven tuple return conserved',returns(d['prepare'])==returns(od['prepare']))
for name in ('result','history'):check('preparation '+name+' construction unchanged',dump(assigned(d['prepare'],name))==dump(assigned(od['prepare'],name)))
check('materialize calls prepare exactly once',calls(d['materialize']).count('prepare(binding, buffers)')==1)
check('materialize has no snapshot constructor','RetainedSnapshot(memory)' not in calls(d['materialize']))
check('materialize retrieves carried view before closure',mat.index('snapshot = prepared_snapshot(memory)')<mat.index("legacy['v9_validate_observed_input_closure'](snapshot, GATE_PATH, gate['input_refs'])"))
check('materialize shared closure precedes full validation',mat.index("legacy['v9_validate_observed_input_closure']")<mat.index("checked['recovery']['validate']"))
check('full recovery validate receives identical snapshot',"checked['recovery']['validate'](snapshot, memory, gate, gate_ref, plan, base, previous, legacy, checked)" in calls(d['materialize']))
check('gate26 field and value construction unchanged',dump(assigned(d['materialize'],'gate'))==dump(assigned(od['materialize'],'gate')) and len(assigned(d['materialize'],'gate').keys)+1==26)
check('materialized return schema and fields unchanged',returns(d['materialize'])==returns(od['materialize']))

# Execute only the source selector and exact extracted closure on fictional bytes.
source_buffers={}
for key in ('legacy','guard','outer','observed_input_closure'):
 p,h=ns['SOURCES'][key];b=Path(p).read_bytes();assert len(b)<2**21 and sha(b)==h;source_buffers[p]=b
post={'strict_json':ns['strict_json'],'same':lambda a,b:a==b}
def selected(change=None):
 s=namespace();buffers=dict(source_buffers)
 if change:
  key,edit=change;p,_=s['SOURCES'][key];buffers[p]=edit(buffers[p]);s['SOURCES'][key]=(p,sha(buffers[p]))
 memory=s['Memory']({p:sha(b) for p,b in buffers.items()},buffers)
 return s,s['retained_pure_functions'](memory,post),memory
live,(legacy,guard),m=selected()
check('exact production selector returns closure',callable(legacy['v9_validate_observed_input_closure']))
check('all source buffers authenticated by selector',set(m.inputs)==set(source_buffers))
check('production constant relation retained',legacy['V9_PYTHON_ALIAS']==live['RetainedSnapshot'].PYTHON_ALIAS and legacy['V9_PYTHON_CANONICAL']==live['PYTHON'] and legacy['V9_PYTHON_SHA']==live['PYTHON_SHA'])
refuse('standalone predicate mismatch refuses',lambda:selected(('observed_input_closure',lambda b:b.replace(b"'complete observed and input maps'",b"'different message'"))))
refuse('missing outer closure refuses',lambda:selected(('outer',lambda b:b.replace(b'def v9_validate_observed_input_closure(',b'def renamed_observed_input_closure('))))
refuse('missing selected constant refuses',lambda:selected(('outer',lambda b:b.replace(b'V9_PYTHON_SHA=',b'V9_OTHER_SHA='))))
data=b'fictional interpreter buffer only';h=sha(data);live['PYTHON_SHA']=h;legacy['V9_PYTHON_SHA']=h
canon=live['PYTHON'];alias=live['RetainedSnapshot'].PYTHON_ALIAS
m=live['Memory']({canon:h},{canon:data});s=live['RetainedSnapshot'](m);s.file(canon,h);s.file(alias,h)
check('production selected closure accepts explicit fictional view',legacy['v9_validate_observed_input_closure'](s,live['GATE_PATH'],m.pins) is None)
s.files.pop(canon);refuse('production selected closure rejects missing explicit canonical view',lambda:legacy['v9_validate_observed_input_closure'](s,live['GATE_PATH'],m.pins))

recovery_path,recovery_hash=ns['SOURCES']['helper'];recovery=Path(recovery_path).read_bytes();assert sha(recovery)==recovery_hash=='bf174f0efc624744185db32f75a1abc375f6d8d6386eec45a5123e1ed75a4204'
rt=ast.parse(recovery);rnames={'need','exact','ref','Inputs'};rn=[n for n in rt.body if isinstance(n,(ast.FunctionDef,ast.ClassDef)) and n.name in rnames]
rs={'Path':PurePosixPath,'re':re,'hashlib':hashlib,'ROOT':str(R),'PYTHON':canon,'PYTHON_SHA':h}
exec(compile(ast.Module(body=rn,type_ignores=[]),'<unchanged canonical Inputs>','exec'),rs)
check('unchanged Inputs accepts canonical map',rs['Inputs'](s,m,m.pins,ns['strict_json']).pins==m.pins)
refuse('unchanged Inputs rejects alias map',lambda:rs['Inputs'](s,m,{alias:h},ns['strict_json']))
refuse('direct Memory still rejects alias buffer',lambda:live['Memory']({alias:h},{alias:data}))
assert sha(SOURCE.read_bytes())==sys.argv[1] and sha(BASE.read_bytes())==sha(old)
result={'schema':'persistent_string_promotion_v4_production_source_integration_v1','source':{'path':str(SOURCE),'sha256':sys.argv[1]},
 'cases':cases,'counts':{k:sum(x['kind']==k for x in cases) for k in ('positive','refusal')},'total':len(cases),
 'all_old_predicate_definitions_conserved_except_explicit_source_generation_adapters':True,
 'source_selector_and_exact_closure_executed_on_fictional_inputs':True,'full_prepare_or_materialize_executed':False,
 'actual_input_alias_binary_or_gate_opened':False,'physical_identity_observed':False,'proof_acceptance':False,'full_port_complete':False}
with Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-builder-independent-source-v4/production-integration-reproduction-results.json').open('x') as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({k:result[k] for k in ('counts','total','full_prepare_or_materialize_executed','proof_acceptance','full_port_complete')},sort_keys=True))
