"""Pure first retry stage: three held buffers, no observation or issuance."""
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
  need(type(buffers)is dict and all(type(p)is str and type(b)is bytes and len(b)<=32*2**20 for p,b in buffers.items())and sum(map(len,buffers.values()))<=128*2**20,'bounded immutable metadata');self.buffers=buffers;self.checked={}
 def raw(self,value):
  p,h=descriptor(value);need(p in self.buffers,'required authenticated metadata missing: '+p);b=self.buffers[p];need(hashlib.sha256(b).hexdigest()==h,'metadata hash mismatch');need(p not in self.checked or self.checked[p]==h,'metadata conflict');self.checked[p]=h;return b
 def doc(self,value):return strict(self.raw(value))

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
