from pathlib import Path
import ast,copy,hashlib,json,re
E=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence');D=E/'persistent-string-promotion-recovery-gate-source-v13/migration/draft01';O=E/'persistent-string-promotion-recovery-gate-source-v13/migration-independent-draft01-v1';p=D/'source_migration_v13.draft.py'
b=p.read_bytes();assert hashlib.sha256(b).hexdigest()=='9bc2acffdbb6034440e5acd03ed86ece1bf2e42e50d8018997f930ce2931356c';s=b.decode();tree=ast.parse(s);checks=[]
def ck(label,value):
 if not value:raise AssertionError(label)
 checks.append(label)
def require(value,message):
 if not value:raise ValueError(message)
def same(a,b):return json.dumps(a,sort_keys=True,allow_nan=False)==json.dumps(b,sort_keys=True,allow_nan=False)
def rejected(label,fn):
 try:fn()
 except (ValueError,KeyError,TypeError):checks.append(label);return
 raise AssertionError('unexpected acceptance: '+label)
old=(E/'persistent-string-promotion-recovery-gate-source-v12/source_migration.py').read_bytes();ck('exact unchanged V12 prefix',hashlib.sha256(old).hexdigest()=='520c1f0bd857c175ce05ad1edb3e0018a0fdda50c9745643e4525d815a9fa9b0'and b.startswith(old))
def defs(text):return {n.name:ast.get_source_segment(text,n)for n in ast.parse(text).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
a,c=defs(old.decode()),defs(s);ck('all24 prior definitions conserved',len(a)==24 and all(c[k]==v for k,v in a.items()))
ck('exact eight added definitions',set(c)-set(a)=={'V13PreparationHistoricalSourceView','_v13_preparation_provenance','_v13_verify_current_recipe','v13_current_plan','v13_preparation_provenance','v13_require_activation','v13_static_provenance','v13_verify_current_recipe'})
constants={n.targets[0].id:ast.literal_eval(n.value)for n in tree.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id.startswith('V13_')}
ck('HELD and exactly three unresolved static anchors',constants['V13_STATUS']=='HELD_PENDING_STATIC_BINDINGS'and {k for k,v in constants['V13_STATIC_PROVENANCE'].items()if v is None}=={'canonical_promotion','v7_independent_preservation_review','v7_root_preservation_disposition'})
ck('exact old and new Preparation source constants',constants['V13_PREP_OLD']=='a7debe5c5dd6c16bbbd344cb089bb72ce6bd52c17e6045a00dec6a70964f0f4e'and constants['V13_PREP_NEW']=='ce2fa82a44048cf90fb3a6ce463321bcea5db737f8f5c8d7e570c7a67afae4d7')
ck('all11 historical recipe anchors remain null',len(constants['V13_INERT_V8_ANCHORS'])==11 and all(v is None for v in constants['V13_INERT_V8_ANCHORS'].values()))
promotion_path=E/'name-string-preparation-v7-canonical-promotion-v1/promote.py';promotion_bytes=promotion_path.read_bytes();ck('immutable promotion source pinned without executing',hashlib.sha256(promotion_bytes).hexdigest()=='3d265ce79464b004f749e4f8414df662bbca95cfb981156939a21b9847c8e17a')
records=[n for n in ast.walk(ast.parse(promotion_bytes))if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='record'];ck('promotion exact record field interface',len(records)==1 and isinstance(records[0].value,ast.Dict)and sorted(ast.literal_eval(k)for k in records[0].value.keys)==constants['V13_PROMOTION_FIELDS'])
selected_names={'v10_ref','V13PreparationHistoricalSourceView','v13_current_plan','v13_require_activation','v13_static_provenance','v13_preparation_provenance','v13_verify_current_recipe'}
selected=[n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name in selected_names];ck('exact pure fixture definition selection',len(selected)==len(selected_names))
ns={'Path':Path,'re':re,'json':json,'hashlib':hashlib,'require':require,'same_json':same,**constants}
exec(compile(ast.Module(body=selected,type_ignores=[]),'<independent-selected-held-v13-fixture>','exec'),ns)
class Trap:
 def __init__(self):self.calls=[]
 def file(self,*a,**kw):self.calls.append((a,kw));raise AssertionError('unexpected file I/O')
 def bind(self,*a,**kw):self.calls.append((a,kw));raise AssertionError('unexpected bind I/O')
 def json(self,*a,**kw):self.calls.append((a,kw));raise AssertionError('unexpected JSON I/O')
trap=Trap()
for name,args in [('v13_require_activation',()),('v13_static_provenance',(trap,)),('v13_preparation_provenance',(trap,{})),('v13_verify_current_recipe',(trap,{},{},{},{},{},{}))]:rejected(name+' held rejection',lambda name=name,args=args:ns[name](*args))
ck('all held public entries reject before reader access',trap.calls==[])
ns['V13_STATUS']='SOURCE_CANDIDATE';rejected('status change alone cannot activate unresolved bindings',ns['v13_require_activation']);ck('unresolved activation still causes no reader accesses',trap.calls==[]);ns['V13_STATUS']=constants['V13_STATUS']
# These globals are fixture-local: owned tiny buffers and fictional paths/hashes, never production inputs.
sha=lambda v:hashlib.sha256(v).hexdigest()
before=b'{"kind":"fictional-before"}';current=b'{"kind":"fictional-current"}';archive=b'fictional-archive';other=b'{"kind":"other"}'
ns.update(V13_PREP_SOURCE='/fictional/current.v',V13_PREP_BEFORE='/fictional/before.v',V13_PREP_OLD=sha(before),V13_PREP_NEW=sha(current),V13_PREP_MANIFEST='/fictional/archive/manifest.json')
data={'/fictional/current.v':current,'/fictional/before.v':before,'/fictional/archive/whole-failed-generation.tar.gz':archive,'/fictional/other.json':other}
provenance={'schema':'persistent_string_promotion_v13_preparation_historical_source_provenance_v1','manifest':{'path':'/fictional/archive/manifest.json','sha256':'1'*64},'archive':{'path':'/fictional/archive/whole-failed-generation.tar.gz','sha256':sha(archive)},'before_source':{'path':'/fictional/before.v','sha256':sha(before)}}
class Snapshot:
 def __init__(self,values):self.values=dict(values);self.calls=[]
 def file(self,path,digest=None):
  path=str(path);self.calls.append(('file',path,digest));actual=sha(self.values[path]);require(actual==digest,'fictional digest mismatch');return actual
 def json(self,path,digest=None):self.file(path,digest);return json.loads(self.values[str(path)])
class BoundOnly:
 def __init__(self,values):self.values=dict(values);self.calls=[]
 def bind(self,path,digest,retain=True,gate=False):
  path=str(path);self.calls.append(('bind',path,digest,retain,gate));require(sha(self.values[path])==digest,'fictional digest mismatch');return self.values[path]if retain else digest
 def json(self,path,digest=None):return json.loads(self.bind(path,digest))
View=ns['V13PreparationHistoricalSourceView']
for mode,reader in [('snapshot',Snapshot(data)),('bound',BoundOnly(data))]:
 v=View(reader,mode,provenance);ck(mode+' constructor reads retained-before and archive',[(x[1],x[2])for x in reader.calls]==[('/fictional/before.v',sha(before)),('/fictional/archive/whole-failed-generation.tar.gz',sha(archive))])
 if mode=='bound':ck('bound constructor uses retain false and ordinary gate',all(x[3:] == (False,False)for x in reader.calls))
 ck(mode+' exact historical source selector',v.selected('/fictional/current.v',sha(before))=='/fictional/before.v')
 ck(mode+' historical file reads owned retained bytes',v.file('/fictional/current.v',sha(before))==sha(before))
 ck(mode+' historical JSON and descriptor routing',v.json('/fictional/current.v',sha(before))=={'kind':'fictional-before'}and v.descriptor({'path':'/fictional/current.v','sha256':sha(before)})=={'kind':'fictional-before'})
 ck(mode+' unrelated path passes unchanged',v.selected('/fictional/other.json',sha(other))=='/fictional/other.json'and v.file('/fictional/other.json',sha(other))==sha(other))
 v.map({'/fictional/current.v':sha(before),'/fictional/other.json':sha(other)});checks.append(mode+' exact map routing')
 rejected(mode+' current digest cannot pass historical source selector',lambda:v.file('/fictional/current.v',sha(current)))
 rejected(mode+' absent digest rejected for historical source',lambda:v.file('/fictional/current.v'))
 rejected(mode+' wrong retained-before digest rejected',lambda:v.file('/fictional/before.v',sha(current)))
 rejected(mode+' map rejects unexpected mode-like list',lambda:v.map([]))
 rejected(mode+' gate binding forbidden',lambda:v.bind('/fictional/current.v',sha(before),gate=True))
 if mode=='snapshot':rejected('snapshot view rejects bound-only call',lambda:v.bind('/fictional/current.v',sha(before)))
 else:ck('bound ordinary bind preserves bytes and retention',v.bind('/fictional/current.v',sha(before))==before and reader.calls[-1][3:]==(True,False))
ck('unwrapped current reader still checks current physical fictional bytes',Snapshot(data).file('/fictional/current.v',sha(current))==sha(current))
for invalid in ['unknown','',None,True]:rejected('invalid reader mode '+repr(invalid),lambda invalid=invalid:View(Snapshot(data),invalid,provenance))
for label,mutate in [('provenance extra key',lambda x:x.update(extra=True)),('wrong provenance schema',lambda x:x.update(schema='old')),('before descriptor wrong digest',lambda x:x['before_source'].update(sha256=sha(current))),('before descriptor wrong path',lambda x:x['before_source'].update(path='/fictional/else.v')),('manifest wrong path',lambda x:x['manifest'].update(path='/fictional/else.json')),('archive wrong path',lambda x:x['archive'].update(path='/fictional/else.gz')),('archive wrong digest',lambda x:x['archive'].update(sha256='0'*64))]:
 bad=copy.deepcopy(provenance);mutate(bad);rejected(label,lambda bad=bad:View(Snapshot(data),'snapshot',bad))
for absent in ['/fictional/before.v','/fictional/archive/whole-failed-generation.tar.gz']:
 values={k:v for k,v in data.items()if k!=absent};rejected('missing owned fictional byte '+absent,lambda values=values:View(Snapshot(values),'snapshot',provenance))
policy={'reserve':7};origin='a'*64;driver='b'*64;descriptor={'path':'/fictional/recipe.json','sha256':'c'*64};recipe={'schema':'persistent_string_promotion_v8_recovery_source_plan_v1','concrete_recipe':{'path':'/fictional/concrete.json','sha256':'d'*64},'command_argv':['fictional'],'expected_request':{'path':'/fictional/request.json','sha256':'e'*64},'destinations':{'build':'/fictional/build8','log':'/fictional/log8','outer_evidence':'/fictional/outer8'},'resource_contract':policy,'producer':{'sha256':driver},'baseline_partial_result':{'sha256':origin},'expected_reuse':577,'expected_fresh':117};recovery={'recipe':descriptor,'current_recipe':descriptor};historical={'resource_contract':policy,'driver_sha256':driver,'partial_certificate_sha256':origin,'expected_reuse':577,'expected_fresh':117,'historical_evidence':{'unchanged':True},'build':'/fictional/old'};untouched=copy.deepcopy(historical)
projected=ns['v13_current_plan'](historical,recovery,recipe);ck('current-plan projection keeps predecessor object unchanged',historical==untouched);ck('current-plan projection preserves historical evidence and resources',projected['historical_evidence']==historical['historical_evidence']and projected['resource_contract']==policy and projected['driver_sha256']==driver and projected['partial_certificate_sha256']==origin);ck('current-plan exact7 updated fields',all(projected[k]==v for k,v in {'recipe':descriptor,'concrete_recipe':recipe['concrete_recipe'],'command_argv':['fictional'],'expected_request_sha256':'e'*64,'build':'/fictional/build8','outer_log':'/fictional/log8','outer_evidence':'/fictional/outer8'}.items()))
for key,value in [('schema','persistent_string_promotion_v7_recovery_source_plan_v1'),('expected_reuse',True),('expected_fresh',116),('resource_contract',{'reserve':8}),('producer',{'sha256':'f'*64}),('baseline_partial_result',{'sha256':'f'*64})]:
 bad=copy.deepcopy(recipe);bad[key]=value;rejected('current-plan rejects '+key,lambda bad=bad:ns['v13_current_plan'](historical,recovery,bad))
# Source-level core composition checks; the private production recipe verifier is not invoked.
core=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='_v13_verify_current_recipe')
call=next(n for n in ast.walk(core)if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='v12_verify_current_recipe')
ck('private core passes exact Prep historical view to unchanged V12 caller',ast.unparse(call)=="v12_verify_current_recipe(V13PreparationHistoricalSourceView(snapshot, 'snapshot', preparation_provenance), old_recovery, historical, loop_provenance, pool_provenance, new_pool_provenance)")
loop=next(n for n in ast.walk(core)if isinstance(n,ast.For)and ast.unparse(n.iter)=="new_plan['modules'].items()")
ck('private core current694 source reads are unwrapped',any(isinstance(n,ast.Call)and ast.unparse(n.func)=='snapshot.file'and ast.unparse(n.args[0])=="ROOT / row['path']"for n in ast.walk(loop)))
ck('all new V13 symbol references are defined',not({n.id for n in ast.walk(tree)if isinstance(n,ast.Name)and isinstance(n.ctx,ast.Load)and n.id.startswith('V13_')}-set(constants)))
result={'schema':'persistent_string_promotion_v13_held_migration_independent_fixture_review_v1','held_component_checks_passed':True,'candidate_source':{'path':str(p),'sha256':hashlib.sha256(b).hexdigest()},'check_count':len(checks),'checks':checks,'source_prefix_conserved':True,'prior_definition_count':24,'added_definition_count':8,'new_blocking_findings':[],'reader_fixtures':'Owned tiny fictional byte buffers, fictional paths and fixture-local hash constants; Snapshot and BoundOnly. No production input map or native bytes.','private_recipe_core_execution':False,'private_recipe_core_source_composition_checked':True,'public_held_entrypoints_reject_before_reader_access':True,'concrete_static_provenance_checked':False,'actual_canonical_source_read':False,'production_entrypoint_executed':False,'final_source_clearance':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=O/'review.json'
with p.open('x')as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'passed':True,'check_count':len(checks),'review':{'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'bytes':p.stat().st_size},'final_source_clearance':False,'full_port_complete':False},sort_keys=True))
