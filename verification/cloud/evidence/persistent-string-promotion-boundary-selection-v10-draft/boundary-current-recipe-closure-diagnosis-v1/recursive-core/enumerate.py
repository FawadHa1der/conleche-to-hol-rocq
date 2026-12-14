"""Static V10-V12 recipe edges with explicit historical physical selectors."""
import ast,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';D=E/'persistent-string-promotion-boundary-selection-v10-draft';O=Path(__file__).parent
SOURCE=E/'persistent-string-promotion-recovery-gate-source-v13/source_migration.py';SOURCE_SHA='b62997ab33ec7ed605cad3a560cb333ec1b6e4e6e6c0c6688e4acdcbfd46f3ed'
BINDING=D/'boundary-bindings.draft.json';BINDING_SHA='7c89eb72c6d14d871fa3756b2d83594adf2ba1f0fa33ee58b042acfafe47721f'
checked={};required={};why={};decoded={};redirected=[]
def read(p,h):
 p=Path(p);assert p.is_relative_to(C)and p.is_file()and not p.is_symlink()
 b=p.read_bytes();assert len(b)<=16*2**20 and hashlib.sha256(b).hexdigest()==h
 assert str(p)not in checked or checked[str(p)]==h;checked[str(p)]=h;return b
def add(v,reason,parse=False):
 p,h=v['path'],v['sha256'];assert p not in required or required[p]==h,(p,required.get(p),h)
 required[p]=h;why.setdefault(p,[]).append(reason)
 if parse:decoded[p]=json.loads(read(p,h));return decoded[p]
assert sys.flags.isolated and sys.dont_write_bytecode
source=read(SOURCE,SOURCE_SHA);tree=ast.parse(source);const={}
for n in tree.body:
 if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name):
  try:const[n.targets[0].id]=ast.literal_eval(n.value)
  except(ValueError,TypeError):pass
selected=json.loads(read(BINDING,BINDING_SHA))['input_refs'];recoveries={}
for version,key in [(10,'V11_FROZEN_V10'),(11,'V12_FROZEN_V11'),(12,'V13_FROZEN_V12')]:recoveries[version]=add(const[key],'prior recovery '+str(version),True)
for version in [10,11,12]:
 recipe=add(recoveries[version]['current_recipe'],'v'+str(version)+' recipe',True)
 docs={key:add(recipe[key],'v'+str(version)+' '+key,True)for key in ['concrete_recipe','expected_request','source_delta','plan','pins','reuse_derivation']}
 for key in ['producer','baseline_partial_result']:add(recipe[key],'v'+str(version)+' '+key)
 for key in ['old_plan','old_pins']:add(docs['source_delta'][key],'v'+str(version)+' delta '+key,True)
 if version>10:
  pending=add(recipe['pending_source_substitution'],'v'+str(version)+' pending',True)
  for key in ['retained_before_source','candidate_source','repair_freeze']:add(pending[key],'v'+str(version)+' pending '+key)
 for name,row in docs['plan']['modules'].items():
  p=str(R/row['path']);h=row['sha256'];original=p
  if p==const['V13_PREP_SOURCE']:assert h==const['V13_PREP_OLD'];p=const['V13_PREP_BEFORE']
  if version==10 and p==const['V11_POOL_SOURCE']:assert h==const['V11_POOL_OLD'];p=const['V11_POOL_BEFORE']
  if version==11 and p==const['V12_POOL_SOURCE']:assert h==const['V12_POOL_OLD'];p=const['V12_POOL_BEFORE']
  if p!=original:redirected.append({'version':version,'logical_path':original,'physical_path':p,'sha256':h})
  add({'path':p,'sha256':h},'v'+str(version)+' canonical mapped '+name)
constructor_resolution={}
for version,before,old,manifest_key in [(10,'V10_BEFORE_SOURCE','V10_OLD_SHA','V10_MANIFEST'),(11,'V11_POOL_BEFORE','V11_POOL_OLD','V11_POOL_MANIFEST'),(12,'V12_POOL_BEFORE','V12_POOL_OLD','V12_POOL_MANIFEST'),(13,'V13_PREP_BEFORE','V13_PREP_OLD','V13_PREP_MANIFEST')]:
 add({'path':const[before],'sha256':const[old]},'v'+str(version)+' historical view constructor retained source')
 p=const[manifest_key];h=selected[p];manifest=json.loads(read(p,h));constructor_resolution[p]=h
 archive=manifest['archive'];add({k:archive[k]for k in ['path','sha256']},'v'+str(version)+' historical view constructor archive')
missing=[];conflicting=[]
for p,h in required.items():
 if selected.get(p)==h:continue
 row={'path':p,'required_sha256':h,'selected_sha256':selected.get(p),'reason':why[p]}
 (missing if p not in selected else conflicting).append(row)
coverage=[]
for n in tree.body:
 if isinstance(n,ast.FunctionDef)and n.name in ['v10_verify_current_recipe','_v11_verify_current_recipe','_v12_verify_current_recipe']:
  calls=[]
  for call in ast.walk(n):
   if isinstance(call,ast.Call):
    f=call.func.id if isinstance(call.func,ast.Name)else ast.unparse(call.func)
    if f in ['v10_doc','snapshot.file','verify_recipe','v10_verify_current_recipe','v11_verify_current_recipe']:calls.append({'line':call.lineno,'expression':ast.get_source_segment(source.decode(),call)})
  coverage.append({'function':n.name,'first_line':n.lineno,'last_line':n.end_lineno,'read_calls':sorted(calls,key=lambda r:r['line'])})
checked[str(Path(__file__))]=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
report={'schema':'promotion_v13_recursive_recipe_core_source_closure_diagnosis_v1','reviewer':'/root/boundary_wrapper_recovery/static_map_peer','source':{'path':str(SOURCE),'sha256':SOURCE_SHA},'binding':{'path':str(BINDING),'sha256':BINDING_SHA},
 'scope':'V10/V11/V12 recipe cores direct metadata, canonical source requests, pending retained/candidate/freeze refs and historical-view constructor source/archive refs. Exact enclosing Preparation/Pool selectors applied; original legacy verify_recipe and separate V11/V12 static-provenance bodies are outside this report.',
 'required_physical_refs':dict(sorted(required.items())),'physical_ref_reasons':dict(sorted(why.items())),'metadata_decoded_refs':{p:required[p]for p in sorted(decoded)},'metadata_decoded_count':len(decoded),'constructor_archive_resolution_metadata':constructor_resolution,
 'physical_canonical_redirects':redirected,'ast_read_site_coverage':coverage,'distinct_required_physical_refs':len(required),'selected_exact':sum(selected.get(p)==h for p,h in required.items()),'missing':missing,'conflicting':conflicting,'checked_source_metadata':dict(sorted(checked.items())),
 'historical_canonical_hashes_not_added_to_current_physical_paths':True,'current_payload_or_archive_bytes_read':False,'migration_or_provider_or_consumer_executed':False,'failed_binding_modified':False,'actual_job_created':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
b=(json.dumps(report,sort_keys=True,indent=2,allow_nan=False)+'\n').encode();out=O/'report.json'
with out.open('xb')as f:f.write(b)
print(json.dumps({'report':{'path':str(out),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)},'distinct_required_physical_refs':len(required),'selected_exact':report['selected_exact'],'missing':missing,'conflicting':conflicting,'metadata_decoded_count':len(decoded),'physical_canonical_redirects':redirected,'full_port_complete':False},sort_keys=True))
