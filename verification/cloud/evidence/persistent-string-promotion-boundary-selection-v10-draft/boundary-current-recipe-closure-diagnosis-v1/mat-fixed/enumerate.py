"""Static fixed MAT source/control maps before the provider-dependent phase."""
import ast,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';D=E/'persistent-string-promotion-boundary-selection-v10-draft';O=Path(__file__).parent
SOURCE=E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py';SOURCE_SHA='5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71'
BINDING=D/'boundary-bindings.draft.json';BINDING_SHA='7c89eb72c6d14d871fa3756b2d83594adf2ba1f0fa33ee58b042acfafe47721f'
checked={};required={};why={};groups={}
def read(p,h):
 p=Path(p);assert p.is_relative_to(C)and p.is_file()and not p.is_symlink()
 b=p.read_bytes();assert len(b)<=16*2**20 and hashlib.sha256(b).hexdigest()==h
 assert str(p)not in checked or checked[str(p)]==h;checked[str(p)]=h;return b
def add(p,h,reason):
 assert p not in required or required[p]==h,(p,required.get(p),h)
 required[p]=h;why.setdefault(p,[]).append(reason);groups.setdefault(reason,set()).add(p)
def refs(value,reason):
 for p,h in value.items():add(p,h,reason)
def doc(value,reason):
 add(value['path'],value['sha256'],reason);return json.loads(read(value['path'],value['sha256']))
def literals(raw):
 out={}
 for n in ast.parse(raw).body:
  if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name):
   try:out[n.targets[0].id]=ast.literal_eval(n.value)
   except(ValueError,TypeError):pass
 return out
assert sys.flags.isolated and sys.dont_write_bytecode
raw=read(SOURCE,SOURCE_SHA);constants=literals(raw);table={k:{'path':v[0],'sha256':v[1]}for k,v in constants['SOURCES'].items()}
selected=json.loads(read(BINDING,BINDING_SHA))['input_refs']
for name,value in table.items():add(value['path'],value['sha256'],'SOURCES fixed table')
add(constants['PYTHON'],constants['PYTHON_SHA'],'canonical interpreter')
plan=doc(table['plan'],'plan direct');root=doc(table['source_root'],'source_closure root direct')
refs(root['checked_files'],'source_closure complete root.checked_files')
refs(plan['source_inputs'],'source_closure complete plan.source_inputs')
guard=literals(read(table['guard']['path'],table['guard']['sha256']))
refs({str(C/(name+'.py')):h for name,h in guard['HELPERS'].items()},'source_closure guard.HELPERS')
base=doc(plan['base_plan'],'prepare base_plan direct');refs(base['source_pins'],'prepare complete base.source_pins')
whitelist=doc(table['precommand_failure_controls'],'precommand whitelist direct');doc(whitelist['root_disposition'],'precommand root disposition direct')
refs(whitelist['checked_files'],'precommand complete whitelist.checked_files')
missing=[];conflicting=[]
for p,h in required.items():
 if selected.get(p)==h:continue
 row={'path':p,'required_sha256':h,'selected_sha256':selected.get(p),'reason':why[p]};(missing if p not in selected else conflicting).append(row)
coverage=[]
for node in ast.parse(raw).body:
 if isinstance(node,ast.FunctionDef)and node.name in ['modules','retained_pure_functions','source_closure','precommand_failure','prepare']:
  calls=[]
  for call in ast.walk(node):
   if isinstance(call,ast.Call):
    name=call.func.id if isinstance(call.func,ast.Name)else ast.unparse(call.func)
    if name in ['memory.raw','memory.doc','memory.map','memory.file','snapshot.file']:calls.append({'line':call.lineno,'expression':ast.get_source_segment(raw.decode(),call)})
  coverage.append({'function':node.name,'first_line':node.lineno,'last_line':node.end_lineno,'direct_memory_calls':sorted(calls,key=lambda r:r['line'])})
checked[str(Path(__file__))]=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
report={'schema':'promotion_v13_mat_fixed_physical_source_closure_diagnosis_v1','reviewer':'/root/boundary_wrapper_recovery/static_map_peer','source':{'path':str(SOURCE),'sha256':SOURCE_SHA},'binding':{'path':str(BINDING),'sha256':BINDING_SHA},
 'scope':'Fixed MAT SOURCES table, canonical interpreter, complete combined root/plan/base maps, guard helper pins and precommand whitelist/disposition. No nested descriptor expansion; no provider logical witness is demanded as a physical leaf.',
 'excluded_from_this_report':['dynamic provenance and legacy predecessor/recipe bodies','helper source_reviews/bundle_checks/later_history','bind_audit_outputs and archive_bytes','all consumer or provider execution'],
 'group_counts':{k:len(v)for k,v in sorted(groups.items())},'required_physical_refs':dict(sorted(required.items())),'physical_ref_reasons':dict(sorted(why.items())),
 'distinct_required_physical_refs':len(required),'selected_exact':sum(selected.get(p)==h for p,h in required.items()),'missing':missing,'conflicting':conflicting,'ast_read_site_coverage':coverage,'checked_source_metadata':dict(sorted(checked.items())),
 'payloads_or_provider_logical_bytes_read':False,'migration_or_provider_or_consumer_executed':False,'failed_binding_modified':False,'actual_job_created':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
b=(json.dumps(report,sort_keys=True,indent=2,allow_nan=False)+'\n').encode();p=O/'report.json'
with p.open('xb')as f:f.write(b)
print(json.dumps({'report':{'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)},'distinct_required_physical_refs':len(required),'selected_exact':report['selected_exact'],'missing':missing,'conflicting':conflicting,'group_counts':report['group_counts'],'full_port_complete':False},sort_keys=True))
