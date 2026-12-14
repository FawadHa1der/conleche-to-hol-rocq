"""Enumerate V13 direct recipe reader edges from source and metadata only."""
import ast,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
D=E/'persistent-string-promotion-boundary-selection-v10-draft';O=Path(__file__).parent
SOURCE=E/'persistent-string-promotion-recovery-gate-source-v13/source_migration.py'
SOURCE_SHA='b62997ab33ec7ed605cad3a560cb333ec1b6e4e6e6c0c6688e4acdcbfd46f3ed'
BINDING=D/'boundary-bindings.draft.json';BINDING_SHA='7c89eb72c6d14d871fa3756b2d83594adf2ba1f0fa33ee58b042acfafe47721f'
audited={};required={};reasons={};decoded={}
def read(p,h):
 p=Path(p);assert p.is_relative_to(C)and p.is_file()and not p.is_symlink()
 b=p.read_bytes();assert len(b)<=16*2**20 and hashlib.sha256(b).hexdigest()==h
 assert str(p)not in audited or audited[str(p)]==h;audited[str(p)]=h;return b
def add(value,reason,decode=False):
 p,h=value['path'],value['sha256'];assert p not in required or required[p]==h
 required[p]=h;reasons.setdefault(p,[]).append(reason)
 if decode:
  decoded[p]=json.loads(read(p,h));return decoded[p]
def save(path,value):
 b=(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
 with path.open('xb')as f:f.write(b)
 return {'path':str(path),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
assert sys.flags.isolated and sys.dont_write_bytecode
source=read(SOURCE,SOURCE_SHA);tree=ast.parse(source);constants={}
for node in tree.body:
 if isinstance(node,ast.Assign)and len(node.targets)==1 and isinstance(node.targets[0],ast.Name):
  try:constants[node.targets[0].id]=ast.literal_eval(node.value)
  except(ValueError,TypeError):pass
binding=json.loads(read(BINDING,BINDING_SHA));selected=binding['input_refs'];assert len(selected)==15714
recipe=add(constants['V13_V8_RECIPE'],'_v13_verify_current_recipe current recipe',True)
prior_recovery=add(constants['V13_FROZEN_V12'],'_v13_verify_current_recipe frozen prior recovery',True)
old_recipe_ref=prior_recovery['current_recipe']
assert old_recipe_ref==constants['V12_V7_RECIPE']
old_recipe=json.loads(read(old_recipe_ref['path'],old_recipe_ref['sha256']))
for key in ['expected_request','plan','pins','reuse_derivation']:add(old_recipe[key],'_v13_verify_current_recipe direct old_recipe '+key,True)
for key in ['concrete_recipe','expected_request','source_delta','plan','pins','pending_source_substitution','reuse_derivation']:
 doc=add(recipe[key],'_v13_verify_current_recipe direct '+key,True)
 if key=='pending_source_substitution':
  for slot in ['retained_before_source','candidate_source','repair_freeze']:add(doc[slot],'_v13_verify_current_recipe pending '+slot)
 if key=='plan':
  assert len(doc['modules'])==694
  for name,row in doc['modules'].items():add({'path':str(R/row['path']),'sha256':row['sha256']},'_v13_verify_current_recipe current canonical '+name)
for key in ['producer','baseline_partial_result']:add(recipe[key],'_v13_verify_current_recipe direct '+key)
for key,value in constants['V13_STATIC_PROVENANCE'].items():add(value,'v13_static_provenance '+key,True)
for key in ['V13_V8_PLAN','V13_V8_PINS','V13_CANDIDATE_ROOT_SOURCE','V13_CANDIDATE_PEER_SOURCE']:add(constants[key],'v13_static_provenance '+key,True)
for key,hkey in [('V13_PREP_SOURCE','V13_PREP_NEW'),('V13_PREP_CANDIDATE','V13_PREP_NEW'),('V13_PREP_BEFORE','V13_PREP_OLD'),('V13_PREP_FAILED_SOURCE','V13_PREP_OLD')]:
 add({'path':constants[key],'sha256':constants[hkey]},'v13_static_provenance source')
add(constants['V13_V8_SOURCE_PEER'],'v13_static_provenance launch source peer')
missing=[];conflicting=[]
for p,h in required.items():
 if selected.get(p)==h:continue
 row={'path':p,'required_sha256':h,'selected_sha256':selected.get(p),'call_sites':reasons[p]}
 (missing if p not in selected else conflicting).append(row)
assert len(required)==724 and len(decoded)==23 and len(missing)==1 and conflicting==[]
missing_path=str(E/'name-string-preparation-v7-syntax-candidate-v1/freeze.json')
missing_hash='f8f4e89bf5feb503fe58c9a2230005dd04c4bda571a1d1df9a4f1747bd7f1f3c'
assert missing[0]['path']==missing_path and missing[0]['required_sha256']==missing_hash
raw=read(missing_path,missing_hash);assert len(raw)==937
coverage=[]
for node in tree.body:
 if isinstance(node,ast.FunctionDef)and node.name in ['_v13_verify_current_recipe','v13_static_provenance','v13_verify_current_recipe','v13_current_plan']:
  calls=[]
  for call in ast.walk(node):
   if not isinstance(call,ast.Call):continue
   name=call.func.id if isinstance(call.func,ast.Name)else ast.unparse(call.func)
   if name in ['v10_doc','snapshot.file','reader.file','reader.bind','v12_verify_current_recipe','v13_static_provenance','_v13_verify_current_recipe']:
    calls.append({'line':call.lineno,'expression':ast.get_source_segment(source.decode(),call),'prior_layer_delegation':name=='v12_verify_current_recipe'})
  coverage.append({'function':node.name,'first_line':node.lineno,'last_line':node.end_lineno,'read_and_delegation_calls':sorted(calls,key=lambda r:r['line'])})
script=Path(__file__);audited[str(script)]=hashlib.sha256(script.read_bytes()).hexdigest()
report={'schema':'promotion_v13_current_recipe_direct_source_closure_diagnosis_v1','reviewer':'/root/boundary_wrapper_recovery/static_map_peer',
 'scope':'All unwrapped V13 current-recipe core and V13 static-provenance direct reads. Recursive V12/V11/V10 legacy predicates remain separately scoped, not silently included.',
 'source':{'path':str(SOURCE),'sha256':SOURCE_SHA},'binding':{'path':str(BINDING),'sha256':BINDING_SHA},
 'required_direct_refs':dict(sorted(required.items())),'direct_ref_reasons':dict(sorted(reasons.items())),
 'required_metadata_decoded_refs':{p:required[p]for p in sorted(decoded)},'required_metadata_decoded_count':len(decoded),
 'old_recipe_resolution_metadata':old_recipe_ref,
 'prior_report_correction':'Initial720-ref report excluded four old_recipe document reads too broadly with the priorlayer delegation. This additive724-ref report includes exact V7 expected_request, plan, pins and reuse_derivation directly read in V13. Prior report/script/return are preserved.',
 'ast_read_site_coverage':coverage,'distinct_required_direct_refs':len(required),'selected_exact':723,'missing':missing,'conflicting':conflicting,
 'missing_actual_file':{'path':missing_path,'sha256':missing_hash,'bytes':len(raw)},
 'diagnosis':'Required repair_freeze is absent from frozen input_refs; its actual bytes match the pending-source descriptor. This is a missing selection edge, not a stale/conflicting hash.',
 'checked_source_metadata':dict(sorted(audited.items())),'current_source_payloads_read':False,'migration_or_provider_or_consumer_executed':False,
 'failed_binding_modified':False,'actual_job_created':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
ref=save(O/'report-v2.json',report)
print(json.dumps({'report':ref,'required_direct_refs':724,'selected_exact':723,'missing':missing,'conflicting':[],'full_port_complete':False},sort_keys=True))
