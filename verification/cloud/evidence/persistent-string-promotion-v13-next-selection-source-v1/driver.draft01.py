"""Pure standalone driver-source stage. Held buffers only; no issuance or I/O."""

import ast,copy,datetime,hashlib,json,math,re

from pathlib import PurePosixPath

R='/workspace/conleche-to-hol-rocq'

C=R+'/verification/cloud'

E=C+'/evidence'

OLD=E+'/persistent-string-promotion-boundary-selection-v10-draft'

D=E+'/persistent-string-promotion-boundary-selection-v11-draft'

FIXED={'binder': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v10-draft/binding-source-v1/build.draft02.py', 'sha256': '0f5c407a4c312bb797f82dda7c1b4bd2790abaf0199d24da3a8c5558713f7a58'}, 'capture': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v10-draft/capture-packet-source-v1/build.py', 'sha256': '39fba8d1d8358ec4d28ea47c0f87941eb549a281ca401d2d36d3683b7ebcc6c9'}, 'configuration': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v10-draft/source-resolution-observation-v1/configuration.resolved.json', 'sha256': 'db52b0893ae3736140289e46289ffe04c79aad41267f31a039e0a91178c9d35d'}, 'declaration': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v10-draft/source-resolution-observation-v1/declaration.json', 'sha256': '9bf8e5511c451c00be6143ba69927498a30493ff12f9e69336b184ccae0295dd'}, 'driver': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v10-draft/selection-resolution-source-v1/resolve.draft03.py', 'sha256': 'f6db91a2185e5458c7fb137eea9742e3fe833ca7e3727512899aa82e89d08e04'}, 'final_plan': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-v13-next-capture-path-plan-v1/final-review.json', 'sha256': 'adb63a0ec3b362b08250389e1df1b50f6ef735718d41daf30d6aa7aa01926097'}, 'freeze': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/name-string-preparation-v7-syntax-candidate-v1/freeze.json', 'sha256': 'f8f4e89bf5feb503fe58c9a2230005dd04c4bda571a1d1df9a4f1747bd7f1f3c'}, 'plan': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-v13-next-capture-path-plan-v1/path-plan.json', 'sha256': '750cdd94e78659ca65879b6670691369e26ad991d4ee2a1d74f4d749fb7fb7f8'}, 'planner': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v10-draft/assembler-source-v1/planner.draft03.py', 'sha256': 'ec1c0319b1aae65a35e3ceec885f41b9029b7db0fe7a5ef22247b96f13afc917'}, 'proposal': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-v13-root-path-proposal-v1/paths.json', 'sha256': 'bd36b9ea0041cd2ceedac014f20bec0a0d1c0337fd6606e57f6b4eb1ccc58f86'}, 'role': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v10-draft/role-static-contract-v1/contract-v2.json', 'sha256': 'f337ea7bede08bcaa53c15ec032db92eec0334870c32424a19554b4cac72a83e'}, 'template': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v10-draft/configuration.pending.json', 'sha256': '7b56cdd71f7bca1eaf3a38c0d42bacf1ee6aae9249f89eb227c17b9863e2b772'}}

FALSE={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}

TARGETS={'proposal':E+'/persistent-string-promotion-v13-root-path-proposal-v2/paths.json','template':D+'/configuration.pending.json','planner':D+'/assembler-source-v1/planner.draft04.py','driver':D+'/selection-resolution-source-v1/resolve.draft04.py','binder':D+'/binding-source-v1/build.draft03.py','capture':D+'/capture-packet-source-v1/build.draft02.py'}

REVIEW_SLOTS=('downstream_component_peer','downstream_component_root','selection_assembler_source_peer','selection_assembler_source_root')

def need(v,m):
 if not v:raise ValueError(m)

def same(a,b):
 if type(a)is not type(b):return False
 if type(a)is dict:return a.keys()==b.keys()and all(same(a[k],b[k])for k in a)
 if type(a)is list:return len(a)==len(b)and all(same(x,y)for x,y in zip(a,b))
 return a==b

def descriptor(value):
 need(type(value)is dict and set(value)=={'path','sha256'},'closed descriptor');p,h=value['path'],value['sha256']
 need(type(p)is str and p.startswith(C+'/')and len(p)<=4096 and str(PurePosixPath(p))==p and '\x00'not in p and '\\'not in p and all(x not in ('','.','..','.env')and not x.endswith('.env')for x in p[1:].split('/')),'canonical cloud metadata path')
 need(type(h)is str and re.fullmatch('[0-9a-f]{64}',h)is not None,'complete lowercase SHA256');return p,h

def pairs(items):
 out={}
 for k,v in items:need(type(k)is str and k not in out,'duplicate JSON key');out[k]=v
 return out

def floating(s):
 v=float(s);need(math.isfinite(v),'finite float');return v

def strict(raw):return json.loads(raw,object_pairs_hook=pairs,parse_float=floating,parse_constant=lambda x:(_ for _ in ()).throw(ValueError('nonfinite JSON')))

def encode(value):
 b=(json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode();need(len(b)<=32*2**20,'bounded generated source metadata');return b

def ref(path,raw):return {'path':path,'sha256':hashlib.sha256(raw).hexdigest()}

class Metadata:
 def __init__(self,buffers):
  need(type(buffers)is dict and all(type(p)is str and type(b)is bytes and len(b)<=32*2**20 for p,b in buffers.items())and sum(map(len,buffers.values()))<=128*2**20,'bounded immutable metadata');self.buffers=buffers;self.checked={};self.declared={}
 def raw(self,value):
  p,h=descriptor(value);need(p in self.buffers,'required authenticated metadata missing: '+p);b=self.buffers[p];need(hashlib.sha256(b).hexdigest()==h,'metadata hash mismatch');need(p not in self.checked or self.checked[p]==h,'metadata conflict');need(p not in self.declared or self.declared[p]==h,'read conflicts with declared clearance pin');self.checked[p]=h;return b
 def doc(self,value):return strict(self.raw(value))
 def claim(self,p,h):
  # Declared review-map pins are not metadata reads and never expand S_C.
  selected_pin(p,h);need(p not in self.declared or self.declared[p]==h,'conflicting declared clearance pins');need(p not in self.checked or self.checked[p]==h,'declaration conflicts with authenticated metadata');self.declared[p]=h

def params(value,schema,keys):
 need(type(value)is dict and set(value)==set(keys)|{'schema',*FALSE},'closed stage parameters')
 need(value['schema']==schema and all(value[k]is False for k in FALSE),'stage schema/no authority')

def constant(node):
 env={'R':R,'ROOT':R,'C':C,'CLOUD':C,'E':E,'EVIDENCE':E,'D':OLD}
 def walk(n):
  if isinstance(n,ast.Constant)and type(n.value)in(str,int,bool,type(None)):return n.value
  if isinstance(n,ast.Name):need(n.id in env,'constant name');return env[n.id]
  if isinstance(n,ast.BinOp)and isinstance(n.op,(ast.Add,ast.Div)):
   a,b=walk(n.left),walk(n.right);return a+b if isinstance(n.op,ast.Add)else PurePosixPath(a)/b
  if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id in('Path','str')and len(n.args)==1 and not n.keywords:return PurePosixPath(walk(n.args[0]))if n.func.id=='Path'else str(walk(n.args[0]))
  if isinstance(n,ast.Dict):return {walk(k):walk(v)for k,v in zip(n.keys,n.values)}
  if isinstance(n,ast.List):return [walk(v)for v in n.elts]
  raise ValueError('unsupported static expression')
 return walk(node)

def assigned(raw,name):
 nodes=[n for n in ast.parse(raw).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id==name];need(len(nodes)==1,'exact assignment '+name);return constant(nodes[0].value)

def replace_assignments(raw,expressions):
 text=raw.decode();tree=ast.parse(text);lines=text.splitlines(keepends=True);offsets=[0]
 for line in lines:offsets.append(offsets[-1]+len(line))
 replacements=[];seen=set()
 for n in tree.body:
  if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in expressions:
   name=n.targets[0].id;need(name not in seen,'unique source assignment');seen.add(name);v=n.value
   replacements.append((offsets[v.lineno-1]+v.col_offset,offsets[v.end_lineno-1]+v.end_col_offset,expressions[name]))
 need(seen==set(expressions),'all explicit assignment slots found')
 for a,b,value in sorted(replacements,reverse=True):text=text[:a]+value+text[b:]
 new=ast.parse(text);old=copy.deepcopy(tree)
 for t in(old,new):
  for n in t.body:
   if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in expressions:n.value=ast.Constant(value='__reviewed_slot__')
 need(ast.dump(old,include_attributes=False)==ast.dump(new,include_attributes=False),'all other module AST conserved')
 # Replacement offsets preserve every byte outside the exact value expressions.
 return text.encode(),{'changed_assignments':sorted(expressions),'all_other_module_AST_unchanged':True,'all_other_source_bytes_unchanged':True}

def selected_pin(p,h):
 need(type(p)is str and 1<len(p)<=4096 and p.startswith('/')and str(PurePosixPath(p))==p and '\x00'not in p and '\\'not in p and all(x not in ('','.','..','.env')and not x.endswith('.env')for x in p[1:].split('/')),'canonical selected path')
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
   m.claim(p,h)
 return root,peer

def _static(m):
 plan=m.doc(FIXED['plan']);review=m.doc(FIXED['final_plan']);need(review['source_plan_review_passed']is True and review['blocking_findings']==[]and review['plan']==FIXED['plan'],'reviewed exact retry path plan')
 oldconfig=m.doc(FIXED['configuration']);olddecl=m.doc(FIXED['declaration']);template=m.doc(FIXED['template']);proposal=m.doc(FIXED['proposal'])
 need(len(olddecl['input_refs'])==15714 and olddecl['file_count']==15714,'fixed old selection count')
 freeze=m.raw(FIXED['freeze']);need(len(freeze)==937 and FIXED['freeze']=={'path':E+'/name-string-preparation-v7-syntax-candidate-v1/freeze.json','sha256':'f8f4e89bf5feb503fe58c9a2230005dd04c4bda571a1d1df9a4f1747bd7f1f3c'},'mandatory exact freeze')
 newproposal=copy.deepcopy(proposal)
 for key,row in plan['proposed_capture_path_changes'].items():need(proposal['paths']['capture'][key]==row['old'],'exact prior path');newproposal['paths']['capture'][key]=row['proposed']
 need(newproposal['paths']['boundary']==proposal['paths']['boundary']and newproposal['paths']['writer']==proposal['paths']['writer'],'all boundary/writer paths unchanged')
 need(newproposal['paths']['capture']['DEST']==proposal['paths']['capture']['DEST']==E+'/persistent-string-promotion-boundary-bindings-v10','unused fixed destination retained')
 newproposal['lexical_absence_observed_now_not_reservation_or_runtime_scan']=False;newproposal['existing_path_collisions']=None
 newproposal['source_only']=True;newproposal['scope']='Held source path proposal only; no current filesystem absence observation or reservation.'
 proposal_raw=encode(newproposal);newtemplate=copy.deepcopy(template)
 newtemplate['known_source_anchors']['root_paths_proposal']=ref(TARGETS['proposal'],proposal_raw)
 for name,value in plan['retain_old_selected_authority_aliases'].items():need(name not in newtemplate['known_source_anchors'],'new ancestry alias');newtemplate['known_source_anchors'][name]=copy.deepcopy(value)
 newtemplate['known_source_anchors']['syntax_candidate_freeze']=copy.deepcopy(FIXED['freeze'])
 newtemplate['explicit_source_map_closures']+=copy.deepcopy(plan['retain_old_planner_shallow_maps'])
 need(all(v is None for v in newtemplate['pending_pre_selection_descriptors'].values()),'all six static review slots remain pending')
 template_raw=encode(newtemplate);planner_raw,delta=replace_assignments(m.raw(FIXED['planner']),{'TEMPLATE':repr(ref(TARGETS['template'],template_raw))})
 files={TARGETS['proposal']:proposal_raw,TARGETS['template']:template_raw,TARGETS['planner']:planner_raw}
 return files,{'schema':'promotion_v13_retry_static_packet_conservation_v1','plan':FIXED['plan'],'changed_proposal_capture_fields':sorted(plan['proposed_capture_path_changes']),'new_proposal_has_no_current_absence_claim':True,'new_known_aliases':sorted(plan['retain_old_selected_authority_aliases']),'mandatory_direct_freeze':FIXED['freeze'],'old_selected_count':15714,'new_selected_count_not_yet_known':True,'all_six_review_slots_pending':True,'planner_delta':delta,'files':{p:ref(p,b)for p,b in files.items()},'actual_paths_written':False,**FALSE}

def build_static(metadata):
 m=Metadata(metadata);files,report=_static(m);report['checked_source_metadata']=dict(sorted(m.checked.items()));return files,report

def _driver(value,m):
 params(value,'promotion_v13_retry_driver_parameters_v1',{'planner_root','planner_peer'})
 files,report=_static(m)
 for p,b in files.items():need(m.raw(ref(p,b))==b,'actual static bytes match pure derivation')
 clearance(m,value['planner_root'],value['planner_peer'],[ref(p,b)for p,b in files.items()],files,'planner')
 old=m.raw(FIXED['driver']);fixed=assigned(old,'FIXED');fixed.update(selection_assembler_source=ref(TARGETS['planner'],files[TARGETS['planner']]),selection_assembler_source_root=copy.deepcopy(value['planner_root']),selection_assembler_source_peer=copy.deepcopy(value['planner_peer']))
 source,delta=replace_assignments(old,{'D':"C/'evidence/persistent-string-promotion-boundary-selection-v11-draft'",'TEMPLATE':repr(ref(TARGETS['template'],files[TARGETS['template']])),'FIXED':repr(fixed)})
 return source,{'schema':'promotion_v13_retry_driver_conservation_v1','source':ref(TARGETS['driver'],source),'parameters':copy.deepcopy(value),'delta':delta,'role_contract_remains_explicit_late_CLI_descriptor':True,'root_records_issued':False,**FALSE}

def build_driver(parameters,metadata):
 m=Metadata(metadata);source,report=_driver(parameters,m);report['checked_source_metadata']=dict(sorted(m.checked.items()));return {TARGETS['driver']:source},report
