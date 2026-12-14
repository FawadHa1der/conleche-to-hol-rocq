"""Author an additive staged draft; preserved first-stage and baseline sources."""
import ast,hashlib
from pathlib import Path
O=Path(__file__).parent.resolve()
old=(O/'build.draft01.py').read_bytes()
assert hashlib.sha256(old).hexdigest()=='d60a19f6cd8b6375b5f065114282e11a66d8b042d880670b134055ee380b96be'
s=old.decode()
static=(O/'static.draft01.py').read_text()
assert hashlib.sha256(static.encode()).hexdigest()=='695e35f4caaa3fe43a9dd710ccc212c19ff1c2ff901013a59a1bea705dae10f7'
def segment(text,name):return ast.get_source_segment(text,next(n for n in ast.parse(text).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name==name))
def replace(a,b):
 global s
 assert s.count(a)==1,a[:90]
 s=s.replace(a,b)
replace(segment(s,'_static'),segment(static,'_static'))
replace("'D':\"C+'/evidence/persistent-string-promotion-boundary-selection-v11-draft'\"","'D':\"C/'evidence/persistent-string-promotion-boundary-selection-v11-draft'\"")
replace(" # The driver's C is a Path, so preserve its original path operator.\n source=source.replace(b\"D=C+'/evidence/persistent-string-promotion-boundary-selection-v11-draft'\",b\"D=C/'evidence/persistent-string-promotion-boundary-selection-v11-draft'\")\n",'')
replace(segment(s,'clearance'),'''def selected_pin(p,h):
 need(type(p)is str and 1<len(p)<=4096 and p.startswith('/')and str(PurePosixPath(p))==p and '\\x00'not in p and '\\\\'not in p and all(x not in ('','.','..','.env')and not x.endswith('.env')for x in p[1:].split('/')),'canonical selected path')
 need(type(h)is str and re.fullmatch('[0-9a-f]{64}',h)is not None,'complete selected SHA256')
 need(p.startswith(R+'/')or p.startswith('/workspace/.proof-native/')or p.startswith('/workspace/.proof-linux/')or(p=='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'and h=='fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'),'exact capture input domain; no Python alias')
def future_paths(files):
 paths=strict(files[TARGETS['proposal']])['paths']
 exact={p for rows in paths.values()for p in rows.values()}
 dirs={paths[r][k]for r,k in [('capture','ATTEMPT'),('capture','DEST'),('boundary','HERE'),('boundary','OUT'),('writer','ATTEMPT'),('writer','DEST')]}
 dirs|={str(PurePosixPath(paths[r]['SELF']).parent)for r in paths}
 dirs.add(E+'/persistent-string-promotion-boundary-preparation-root-launch-v11')
 exact.add(E+'/persistent-string-promotion-boundary-preparation-acceptance-contract-v11.json')
 return exact,dirs
def external_path(value,files):
 p,h=descriptor(value);exact,dirs=future_paths(files)
 need(p not in set(TARGETS.values())|exact|dirs and not any(p.startswith(q+'/')for q in dirs),'external review/role must not alias generated source or operational output')
 need(not p.startswith(D+'/source-resolution-observation-'),'external review/role must not alias source observation output')
 return p,h
def clearance(m,root_ref,peer_ref,required,files,stage):
 rp,rh=external_path(root_ref,files);pp,ph=external_path(peer_ref,files)
 need(rp!=pp,'distinct root and independent source record paths');root,peer=m.doc(root_ref),m.doc(peer_ref)
 need(root['issuer']=='root'and root['independent_source_review']==peer_ref,'explicit root/peer source join')
 required_map={v['path']:v['sha256']for v in required};exact,dirs=future_paths(files)
 downstream={'planner':{'driver','binder','capture'},'driver':{'binder','capture'},'binder':{'capture'}}[stage]
 forbidden=exact|dirs|{TARGETS[k]for k in downstream}
 for record,own,other in [(root,rp,pp),(peer,pp,rp)]:
  need(type(record)is dict and record['source_review_passed']is True and record['blocking_findings']==[]and all(record[k]is False for k in FALSE),'positive source-only clearance')
  checked=record['checked_files'];need(type(checked)is dict and all(checked.get(p)==h for p,h in required_map.items()),'complete required concrete source pins')
  if stage=='planner':need(checked==required_map,'planner runtime source map is exactly concrete three pins')
  for p,h in checked.items():
   selected_pin(p,h)
   need(p!=own and p not in forbidden and not any(p.startswith(q+'/')for q in dirs)and not p.startswith(D+'/source-resolution-observation-'),'clearance excludes self and dependent output')
   if p==other:need(record is root and h==ph,'only root may retain exact peer pin')
 return root,peer''')
replace("clearance(m,value['planner_root'],value['planner_peer'],[ref(p,b)for p,b in files.items()])","clearance(m,value['planner_root'],value['planner_peer'],[ref(p,b)for p,b in files.items()],files,'planner')")
replace("clearance(m,value['driver_root'],value['driver_peer'],[driver_ref])","files,_=_static(m);clearance(m,value['driver_root'],value['driver_peer'],[driver_ref],files,'driver')")
replace("clearance(m,parameters['binder_root'],parameters['binder_peer'],[binder_ref])","files,_=_static(m);clearance(m,parameters['binder_root'],parameters['binder_peer'],[binder_ref],files,'binder')")
replace("role=m.doc(parameters['role_contract']);oldrole=m.doc(FIXED['role'])","external_path(parameters['role_contract'],files);role=m.doc(parameters['role_contract']);oldrole=m.doc(FIXED['role'])")
replace("need(set(role)==set(oldrole)and role['schema']==oldrole['schema']and role['issuer']=='root','closed root static role contract')","need(type(role)is dict and set(role)==set(oldrole)and role['schema']==oldrole['schema']and role['issuer']=='root','closed root static role contract')")
replace("refs=role['source_references'];need(set(refs)==set(oldrole['source_references']),'role source-reference slots')","""for key in ('initial_selection_scope','excluded_until_later','allocation_obligations'):
  need(type(role[key])is list and len(role[key])>0 and all(type(x)is str and bool(x.strip())for x in role[key]),'explicit role '+key)
 roles={'boundary','capsule_U','capture_acceptance','capture_source','fresh_scan','post_and_guard','writer'}
 need(type(role['later_required_controls'])is dict and set(role['later_required_controls'])==roles and all(type(x)is str and bool(x.strip())for x in role['later_required_controls'].values()),'closed later role obligations')
 need(type(role['root_planner_authorship_clarification'])is str and bool(role['root_planner_authorship_clarification'].strip()),'explicit role authorship')
 refs=role['source_references'];need(type(refs)is dict and set(refs)==set(oldrole['source_references']),'role source-reference slots')""")
replace("stamp=datetime.datetime.fromisoformat(role['recorded_utc']);need(stamp.utcoffset()==datetime.timedelta(0),'role UTC')","need(type(role['recorded_utc'])is str,'role UTC text');stamp=datetime.datetime.fromisoformat(role['recorded_utc']);need(stamp.tzinfo is not None and stamp.utcoffset()==datetime.timedelta(0),'role UTC')")
replace("need(projection['physical_input_refs']==policy['required_physical_base']and len(projection['physical_input_refs'])==15311,'unchanged full fixed physical base')","""need(projection['physical_input_refs']==policy['required_physical_base']and len(projection['physical_input_refs'])==15311 and projection['physical_file_count']==15311,'unchanged full fixed physical base')
 need(projection['logical_obligations_pruned']is projection['source_or_runtime_activation']is False,'projection no authority')
 need(len(policy['G7']['selected_logical_obligations'])==1528 and len(policy['whole_representations'])==2,'all fixed logical representations retained')
 need(configuration['history']=={'authoritative_history_issued':False,'controls':68,'genuine_null_session_preserved':True,'jobs':13,'leaders':704},'ordinary13 history unchanged; capture failure remains control')""")
replace("need(type(p)is str and p.startswith('/')and str(PurePosixPath(p))==p and '..'not in PurePosixPath(p).parts and type(h)is str and re.fullmatch('[0-9a-f]{64}',h),'canonical selected pin')","selected_pin(p,h)")
replace("need(p not in logical|future|dirs and not any(p.startswith(q+'/')for q in dirs),'logical/future/self-output selection forbidden')","""need(p not in logical|future|dirs|{TARGETS[k]for k in ('driver','binder','capture')}and not any(p.startswith(q+'/')for q in dirs)and not p.startswith(D+'/source-resolution-observation-'),'logical/future/self-output selection forbidden')""")
replace("need(set(row)=={'declared_count','descriptor','field','required_pass_field','role'}and row['descriptor']==known[row['role']]and row['field']=='checked_files','exact named map authority')","need(type(row)is dict and set(row)=={'declared_count','descriptor','field','required_pass_field','role'}and row['descriptor']==known[row['role']]and row['field']=='checked_files','exact named map authority')")
replace("record=m.doc(expected[name]);need(record['source_review_passed']is True and record['blocking_findings']==[]and all(record[k]is False for k in FALSE),'current source review no authority');merge(record['checked_files'],name+'.checked_files')","""record=m.doc(expected[name]);need(record['source_review_passed']is True and record['blocking_findings']==[]and all(record[k]is False for k in FALSE),'current source review no authority')
  if name.endswith('_root'):need(record['issuer']=='root','root source issuer')
  merge(record['checked_files'],name+'.checked_files')
 for source_name,root_name,peer_name in [('downstream_builder','downstream_component_root','downstream_component_peer'),('selection_assembler_source','selection_assembler_source_root','selection_assembler_source_peer')]:
  source=known[source_name]if source_name in known else expected[source_name];root=m.doc(expected[root_name]);peer=m.doc(expected[peer_name])
  need(root['independent_source_review']==expected[peer_name],'selected root/peer join')
  need(all(record['checked_files'].get(source['path'])==source['sha256']for record in (root,peer)),'selected source coverage')""")
replace("declaration['base_file_count']==15311","type(declaration['base_file_count'])is int and declaration['base_file_count']==15311")
ast.parse(s)
with(O/'build.draft02.py').open('xb')as f:f.write(s.encode())
print({'source_sha256':hashlib.sha256(s.encode()).hexdigest(),'bytes':len(s.encode()),'source_only':True,'actual_target_writes':False})
