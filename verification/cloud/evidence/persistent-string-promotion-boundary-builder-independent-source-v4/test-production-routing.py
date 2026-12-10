"""Independent production-body routing spies: fictional buffers and mocked historical validators.

No actual boundary, gate, interpreter, resource or process is read or created.
Calling these bodies with mocks is not execution of full production validation.
"""
import ast,copy,datetime,hashlib,json,types
from pathlib import Path,PurePosixPath
R=Path('/workspace/conleche-to-hol-rocq');E=R/'verification/cloud/evidence';H=E/'persistent-string-promotion-boundary-builder-independent-source-v4'
P=E/'persistent-string-promotion-boundary-builder-source-v4/materialize_boundary.py';SHA='b8613cf43381e69ba0f5823055a0fdcdca0e9d2831ac9e7a1fd205c6c032bcd5'
raw=P.read_bytes();assert hashlib.sha256(raw).hexdigest()==SHA
OLD=E/'persistent-string-promotion-boundary-builder-source-v3/materialize_boundary.py';old=OLD.read_bytes();assert hashlib.sha256(old).hexdigest()=='723bfaff98e69a26868b438e960b925df6a47ed51a9cb2a2d91befb5a963ab4f'
def module():
 n={'__name__':'_fictional_v4_routing','__file__':str(P)};exec(compile(raw,str(P),'exec'),n);return n
real=module();helper_path,helper_sha=real['SOURCES']['helper'];helper_raw=Path(helper_path).read_bytes();assert hashlib.sha256(helper_raw).hexdigest()==helper_sha=='bf174f0efc624744185db32f75a1abc375f6d8d6386eec45a5123e1ed75a4204'
outer_path,outer_sha=real['SOURCES']['outer'];outer_raw=Path(outer_path).read_bytes();assert hashlib.sha256(outer_raw).hexdigest()==outer_sha
cnames={'V9_PYTHON_ALIAS','V9_PYTHON_CANONICAL','V9_PYTHON_SHA'}
closure_nodes=[x for x in ast.parse(outer_raw).body if isinstance(x,ast.Assign)and len(x.targets)==1 and isinstance(x.targets[0],ast.Name)and x.targets[0].id in cnames or isinstance(x,ast.FunctionDef)and x.name=='v9_validate_observed_input_closure']
cases=[]
def check(name,operation,accepted=True):
 try:operation()
 except (ValueError,KeyError,TypeError,AssertionError)as error:
  if accepted:raise
  cases.append({'name':name,'accepted':False,'error_type':type(error).__name__,'error':str(error)})
 else:
  assert accepted,name+' unexpectedly accepted';cases.append({'name':name,'accepted':True})
def need(value):assert value

# Whole-module conservation, including assignments outside definitions.
t,ot=ast.parse(raw),ast.parse(old);d={x.name:x for x in t.body if isinstance(x,(ast.FunctionDef,ast.ClassDef))};od={x.name:x for x in ot.body if isinstance(x,(ast.FunctionDef,ast.ClassDef))}
changed={'RetainedSnapshot','retained_pure_functions','source_closure','prepare','materialize'}
check('exact changed definition set',lambda:need({k for k in od if ast.dump(od[k],include_attributes=False)!=ast.dump(d[k],include_attributes=False)}==changed))
normalized=copy.deepcopy(t);normalized.body=[x for x in normalized.body if not(isinstance(x,ast.FunctionDef)and x.name=='prepared_snapshot')]
for i,x in enumerate(normalized.body):
 if isinstance(x,(ast.FunctionDef,ast.ClassDef))and x.name in changed:normalized.body[i]=copy.deepcopy(od[x.name])
 if isinstance(x,ast.Assign)and any(isinstance(y,ast.Name)and y.id in ('SOURCES','OUTPUT')for y in x.targets):
  key=x.targets[0].id;normalized.body[i]=copy.deepcopy(next(y for y in ot.body if isinstance(y,ast.Assign)and isinstance(y.targets[0],ast.Name)and y.targets[0].id==key))
normalized.body[0]=copy.deepcopy(ot.body[0])
check('all remaining module AST conserved after exact declared substitutions',lambda:need(ast.dump(normalized,include_attributes=False)==ast.dump(ot,include_attributes=False)))
oldns={'__name__':'_old_v3','__file__':str(OLD)};exec(compile(old,str(OLD),'exec'),oldns)
check('exact six dependency replacements and one shared source addition',lambda:need(set(real['SOURCES'])-set(oldns['SOURCES'])=={'observed_input_closure'}and{k for k in oldns['SOURCES']if oldns['SOURCES'][k]!=real['SOURCES'][k]}=={'plan','guard','outer','helper','source_root','source_peer'}))

# Actual Memory, retained adapter, getter, Inputs, and selected V9 closure operate on fictional buffers.
# Historical validators/source closure/archive semantics are deliberate spies, never accepted as production evidence.
def fixture(omit_alias=False,remove_input=False):
 n=module();trace=[];views=[];validation=[];buffers={};original_sha=n['PYTHON_SHA'];data=b'fictional interpreter model, not an installed binary\n';h=n['digest'](data);n['PYTHON_SHA']=h
 canon=n['PYTHON'];alias=n['RetainedSnapshot'].PYTHON_ALIAS;root=str(R/'fictional-v4-routing')
 def add(path,value):
  b=value if type(value)is bytes else n['encode'](value);buffers[path]=b;return {'path':path,'sha256':n['digest'](b)}
 add(canon,data);preimport=add(root+'/preimport-source',b'fictional module');source_control=add(root+'/source-control',b'fictional source clearance');base_source=add(root+'/base-source',b'fictional base source')
 disposition=add(root+'/root-disposition.json',{'fictional':True});absence=add(root+'/absence.json',{'fictional':True});peer=add(root+'/peer.json',{'fictional':True})
 base={'source_pins':{base_source['path']:base_source['sha256']},'recipe':{'sha256':'a'*64},'expected_request_sha256':'b'*64,'concrete_recipe':{'fictional':True},'command_argv':['fictional-not-dispatched'],'resource_contract':{'fictional':True}}
 base_ref=add(root+'/base-plan.json',base);plan={'schema':'persistent_string_promotion_recovery_source_plan_v9','actual_anchors':{str(i):None for i in range(18)},'base_plan':base_ref,'destinations':{'fictional':True},'ready':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
 plan_ref=add(root+'/source-plan.json',plan);n['SOURCES']=dict(n['SOURCES']);n['SOURCES']['plan']=(plan_ref['path'],plan_ref['sha256'])
 Base=n['RetainedSnapshot']
 class TracedSnapshot(Base):
  def __init__(self,memory):super().__init__(memory);views.append(self);trace.append(('construct',id(self)))
  def read(self,path,expected=None,retain=True):trace.append(('read',str(path)));return super().read(path,expected,retain)
 n['RetainedSnapshot']=TracedSnapshot
 hn={'__name__':'_fictional_inputs','__file__':helper_path};exec(compile(helper_raw,helper_path,'exec'),hn);hn['PYTHON_SHA']=h
 cn={'Path':PurePosixPath,'require':n['require']};exec(compile(ast.Module(body=closure_nodes,type_ignores=[]),'<exact V9 closure source>','exec'),cn);assert cn['V9_PYTHON_SHA']==original_sha;cn['V9_PYTHON_SHA']=h
 def closure(snapshot,gate,pins):trace.append(('closure',id(snapshot)));return cn['v9_validate_observed_input_closure'](snapshot,gate,pins)
 def verify_recipe(snapshot,base):
  trace.append(('legacy_recipe',id(snapshot)));assert preimport['path']in snapshot.files and source_control['path']in snapshot.files and base_source['path']in snapshot.files
  if not omit_alias:snapshot.file(alias,h)
 def predecessors(snapshot,base):
  trace.append(('legacy_predecessors',id(snapshot)))
  if remove_input:snapshot.memory.pins.pop(preimport['path'])
  return {'fictional':True}
 legacy={'verify_recipe':verify_recipe,'predecessors':predecessors,'v9_validate_observed_input_closure':closure}
 def source_reviews(inputs):trace.append(('source_reviews',id(inputs.snapshot)))
 def bundle_checks(inputs,*args):trace.append(('bundle_checks',id(inputs.snapshot)));return {'fictional':True}
 def later_history(memory,history_ref,*args):trace.append(('later_history',None));return [{'pid':101,'pgrp':101}],[202],datetime.datetime(2030,1,1,tzinfo=datetime.timezone.utc),[1,2]
 def validate(snapshot,memory,gate,gate_ref,*args):
  trace.append(('full_validate_spy',id(snapshot)));assert snapshot is views[0]and snapshot is memory._prepared_snapshot and alias in snapshot.files and snapshot.files is not memory.files
  assert gate['input_refs']==memory.pins and alias not in gate['input_refs']and gate_ref['path']==n['GATE_PATH']
  validation.append(snapshot);return {'fictional_full_validation_spy_only':True}
 recovery={'Inputs':hn['Inputs'],'source_reviews':source_reviews,'bundle_checks':bundle_checks,'later_history':later_history,'validate':validate}
 checked={'recovery':recovery,'post':{'strict_json':n['strict_json']}}
 def modules(memory):trace.append(('modules',None));memory.file(preimport['path'],preimport['sha256']);return checked
 def source_closure(memory,*args):trace.append(('source_closure',None));memory.file(source_control['path'],source_control['sha256']);return {'recorded_utc':'2029-01-01T00:00:00+00:00'}
 n['modules']=modules;n['retained_pure_functions']=lambda *args:(legacy,{}) ;n['source_closure']=source_closure
 n['precommand_failure']=lambda *args:trace.append(('precommand_failure_spy',None))
 n['bind_audit_outputs']=lambda *args:trace.append(('bind_audit_outputs_spy',None))
 n['archive_bytes']=lambda *args:(trace.append(('archive_bytes_spy',None))or{'fictional':True})
 getter=n['prepared_snapshot']
 def get(memory):trace.append(('private_getter',id(memory._prepared_snapshot)));return getter(memory)
 n['prepared_snapshot']=get
 binding={k:None for k in n['BINDING_KEYS']};binding.update(schema='persistent_string_promotion_v8_boundary_bindings_v1',issuer='root',recorded_utc='2030-01-01T00:00:00+00:00',input_refs={p:n['digest'](b)for p,b in buffers.items()},auditor_bundle={'root_disposition':disposition},post_disposition_jobs=[],all_jobs_since_disposition_listed=True,all_command_receipts_listed=True,all_known_control_pids=[],proof_acceptance=False,full_port_complete=False)
 issuance={'schema':'persistent_string_promotion_v8_root_boundary_issuance_v1','issuer':'root','issued_utc':'2030-01-01T01:00:00+00:00','one_shot':True,'serial_slot_assigned':True,'fresh_root_absence':absence,'independent_boundary_review':peer,'proof_acceptance':False,'full_port_complete':False}
 return n,binding,buffers,issuance,trace,views,validation

def prepare_positive():
 n,b,buf,i,trace,views,validation=fixture();returned=n['prepare'](b,buf);assert len(returned)==7
 prepared,memory=returned[:2];snapshot=views[0];assert len(views)==1 and len(prepared)==14
 assert snapshot is memory._prepared_snapshot and snapshot.files is memory._prepared_snapshot_identity[1]and snapshot.files is not memory.files
 assert snapshot.files==memory._prepared_snapshot_observations and snapshot.files is not memory._prepared_snapshot_observations
 assert snapshot.PYTHON_ALIAS in snapshot.files and snapshot.PYTHON_ALIAS not in memory.pins and snapshot.PYTHON_ALIAS not in memory.files and snapshot.PYTHON_ALIAS not in memory.inputs
 assert trace[1]==('read',n['PYTHON'])and trace.index(('modules',None))>1
 names=[x[0]for x in trace];assert names.index('legacy_recipe')<names.index('legacy_predecessors')<names.index('closure')<names.index('source_reviews')<names.index('bundle_checks')<names.index('later_history')<names.index('bind_audit_outputs_spy')<names.index('archive_bytes_spy')<names.index('private_getter')
 assert all(prepared[k]is False for k in ('physical_identity_or_current_absence_observed','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete'))
 assert not validation
check('mocked prepare body routes full ordered phases and unchanged seven-tuple/private view',prepare_positive)
# Use one fixture per refusal to avoid mixing namespaces or interpreting mismatched fixture failures.
f=fixture(True);check('same-fixture alias omission rejected by completed getter',lambda:f[0]['prepare'](f[1],f[2]),False)
f=fixture(remove_input=True);check('exact closure in prepare rejects omitted mapped preimport input',lambda:f[0]['prepare'](f[1],f[2]),False)

def materialize_positive():
 n,b,buf,i,trace,views,validation=fixture();result=n['materialize'](b,buf,i);assert len(views)==1 and validation==[views[0]]
 assert [x[1]for x in trace if x[0]=='closure']==[id(views[0]),id(views[0])]
 assert [x[1]for x in trace if x[0]=='private_getter']==[id(views[0]),id(views[0])]
 assert len(result['gate'])==26 and result['gate_ref']['path'].endswith('/persistent-string-promotion-boundary-bindings-v9/root-one-shot-gate.json')
 assert result['gate_ref']['path']==n['GATE_PATH']and result['history_ref']['path']==n['HISTORY_PATH']
 assert result['actual_guard_invoked']is False and result['physical_identity_or_current_absence_observed']is False and result['compiler_launch_authorized']is False and result['proof_acceptance']is False and result['full_port_complete']is False
check('mocked materialize body reuses exact prepared view through both closures and final validator spy',materialize_positive)

for label,mutate in [
 ('fresh-empty snapshot replacement',lambda n,m,s:setattr(m,'_prepared_snapshot',n['RetainedSnapshot'](m))),
 ('observation dict replacement',lambda n,m,s:setattr(s,'files',dict(s.files))),
 ('alias observation deletion',lambda n,m,s:s.files.pop(n['RetainedSnapshot'].PYTHON_ALIAS)),
 ('canonical observation deletion',lambda n,m,s:s.files.pop(n['PYTHON'])),
 ('saved-copy aliasing live map',lambda n,m,s:setattr(m,'_prepared_snapshot_observations',s.files)),
 ('saved-copy aliasing Memory map',lambda n,m,s:setattr(m,'_prepared_snapshot_observations',m.files)),
 ('identity anchor deletion',lambda n,m,s:delattr(m,'_prepared_snapshot_identity')),
 ('canonical retained byte mutation',lambda n,m,s:m.buffers.__setitem__(n['PYTHON'],b'changed')),
 ('wrong alias resolution',lambda n,m,s:setattr(s,'bind',lambda path,original=s.bind,n=n:(PurePosixPath(str(path)),PurePosixPath(n['PYTHON']+'.wrong'))if str(path)==n['RetainedSnapshot'].PYTHON_ALIAS else original(path))),
]:
 n,b,buf,i,trace,views,validation=fixture();returned=n['prepare'](b,buf);mutate(n,returned[1],views[0]);n['prepare']=lambda *args,returned=returned:returned
 check('materialize retrieval/closure refuses '+label,lambda n=n,b=b,buf=buf,i=i:n['materialize'](b,buf,i),False);assert not validation

for key,value in [('one_shot',1),('serial_slot_assigned',False),('proof_acceptance',True),('full_port_complete',0)]:
 n,b,buf,i,trace,views,validation=fixture();i[key]=value
 check('inert/widened issuance refused before routing '+key,lambda n=n,b=b,buf=buf,i=i:n['materialize'](b,buf,i),False);assert not views and not validation
assert hashlib.sha256(P.read_bytes()).hexdigest()==SHA
result={'schema':'persistent_string_promotion_v4_independent_production_routing_spies_v1','source':{'path':str(P),'sha256':SHA},'cases':cases,'total':len(cases),'positive':sum(x['accepted']for x in cases),'refusal':sum(not x['accepted']for x in cases),
 'source_only':True,'source_bodies_used_with_explicitly_mocked_historical_predicates':True,'actual_memory_adapter_getter_Inputs_and_selected_closure_on_fictional_true_hash_buffers':True,'fixture_only_python_and_plan_digests_rebound':True,
 'full_production_prepare_or_materialize_executed':False,'actual_input_alias_interpreter_resource_process_or_gate_accessed':False,'operational_gate_written':False,'proof_acceptance':False,'full_port_complete':False}
with(H/'production-routing-results.json').open('x')as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({k:result[k]for k in ('total','positive','refusal','source_only','full_production_prepare_or_materialize_executed','full_port_complete')},sort_keys=True))
