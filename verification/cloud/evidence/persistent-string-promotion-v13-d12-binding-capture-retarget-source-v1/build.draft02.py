"""Pure D12 source retargets. Inputs and outputs are held bytes; no operational calls."""
import ast,copy,hashlib,json,math,re
from datetime import datetime,timedelta
from pathlib import PurePosixPath

R='/workspace/conleche-to-hol-rocq';C=R+'/verification/cloud';E=C+'/evidence'
D11=E+'/persistent-string-promotion-boundary-selection-v11-draft'
D12=E+'/persistent-string-promotion-boundary-selection-v12-draft'
DRIVER=D12+'/selection-resolution-source-v1/resolve.draft01.py'
BINDER=D12+'/binding-source-v1/build.draft01.py'
CAPTURE_BUILDER=D12+'/capture-packet-source-v1/build.draft01.py'
KNOWN=D12+'/capture-packet-source-v1/PARAMETERS.known.json'
MAT={'path':E+'/persistent-string-promotion-boundary-builder-source-v9/materialize_boundary.py','sha256':'3f5ca42afef8c951f974ffbde208ed73bb4eb373c67ea71aadbacfd4854dce2c'}
MAT_ROOT=C+'/persistent-string-promotion-boundary-builder-root-source-review-v9.json'
MAT_PEER=C+'/persistent-string-promotion-boundary-builder-independent-source-review-v9.json'
FIXED={
 'binder':{'path':D11+'/binding-source-v1/build.draft03.py','sha256':'696e84ba4202865adad464440e4106569b1c73800689235f6660ba5b0908ba5b'},
 'capture':{'path':D11+'/capture-packet-source-v1/build.draft02.py','sha256':'7b40531d5445c4c939c22c758629506cfa33a8642daa57c6db42ce89bcc7e4b3'},
 'known':{'path':E+'/persistent-string-promotion-v13-downstream-summary-integration-source-v1/PARAMETERS.known.json','sha256':'6340fae368ddf7a122e78c48a58f300da76ee1d8a4bec58831f3a4511067ed29'},
 'downstream':{'path':E+'/persistent-string-promotion-v13-downstream-summary-integration-source-v1/build.py','sha256':'3a25e4cc1e7e5e7d0b2bccbd93294dcf1ad28482dc5608a3bb44ccb4d942289f'},
 'old_proposal':{'path':E+'/persistent-string-promotion-v13-root-path-proposal-v2/paths.json','sha256':'55b15c2509667ad54756b9e52658a78af765204175220d85989c4dcbb7e06028'},
 'choice':{'path':E+'/persistent-string-promotion-v13-d12-path-choice-root-v1/selection.json','sha256':'3d8ee4174e33dcb3a1884f21f30921a69f25f9f5ab90f7944ba84105bc5eab3c'},
 'companion':{'path':E+'/persistent-string-promotion-v13-d12-path-choice-root-v1/companion-selection.json','sha256':'9fa93370cd6d592eb036031ff14fe8eef9d9b349e71a28b195d4553cc9da2ab0'},
}
FALSE={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
MAX_LEAF=16*2**20;MAX_TOTAL=64*2**20

def need(ok,label):
 if not ok:raise ValueError(label)
def sha(b):return hashlib.sha256(b).hexdigest()
def same(a,b):
 if type(a)is not type(b):return False
 if type(a)is dict:return a.keys()==b.keys()and all(same(a[k],b[k])for k in a)
 if type(a)is list:return len(a)==len(b)and all(same(x,y)for x,y in zip(a,b))
 return a==b
def path(p):
 need(type(p)is str and 1<len(p)<=4096 and p.startswith(C+'/')and chr(0)not in p and chr(92)not in p and str(PurePosixPath(p))==p and '..'not in PurePosixPath(p).parts,'canonical Cloud source path')
 return p
def descriptor(d,expected=None):
 need(type(d)is dict and set(d)=={'path','sha256'},'closed resolved descriptor')
 p=path(d['path']);h=d['sha256'];need(type(h)is str and re.fullmatch('[0-9a-f]{64}',h)is not None,'complete resolved SHA256')
 if expected is not None:need(p==expected,'exact descriptor role path')
 return p,h
def pairs(rows):
 d={}
 for k,v in rows:need(type(k)is str and k not in d,'unique JSON keys');d[k]=v
 return d
def floating(v):
 x=float(v);need(math.isfinite(x),'finite JSON float');return x
def strict(b):return json.loads(b,object_pairs_hook=pairs,parse_float=floating,parse_constant=lambda x:(_ for _ in ()).throw(ValueError('finite JSON')))
def encode(d):
 b=(json.dumps(d,sort_keys=True,indent=2,allow_nan=False)+'\n').encode();need(len(b)<=MAX_LEAF,'bounded held source metadata');return b
def utc(v):
 need(type(v)is str,'explicit recorded UTC')
 d=datetime.fromisoformat(v.replace('Z','+00:00'));need(d.tzinfo is not None and d.utcoffset()==timedelta(0),'explicit zero-offset UTC');return d
def false(d):need(all(k in d and d[k]is False for k in FALSE),'source-only false authority flags')

class Metadata:
 def __init__(self,buffers):
  need(type(buffers)is dict,'explicit source buffers')
  for p,b in buffers.items():
   path(p);need(PurePosixPath(p).suffix in {'.py','.json','.md','.txt'}and type(b)is bytes and len(b)<=MAX_LEAF,'bounded immutable source metadata buffer')
  need(sum(map(len,buffers.values()))<=MAX_TOTAL,'bounded aggregate source buffers')
  self.buffers=buffers;self.checked={};self.declared={}
 def raw(self,d):
  p,h=descriptor(d);need(p in self.buffers,'source buffer supplied');b=self.buffers[p]
  need(sha(b)==h,'authenticated source buffer hash')
  need(p not in self.checked or self.checked[p]==h,'consistent authenticated source hash')
  need(p not in self.declared or self.declared[p]==h,'declared map agrees with later authenticated source')
  self.checked[p]=h;return b
 def doc(self,d):return strict(self.raw(d))
 def claim(self,p,h):
  descriptor({'path':p,'sha256':h})
  need(p not in self.checked or self.checked[p]==h,'declared map agrees with prior authenticated source')
  need(p not in self.declared or self.declared[p]==h,'consistent declared source map claim')
  self.declared[p]=h

def assignment(b,name):
 nodes=[n for n in ast.parse(b).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id==name for t in n.targets)]
 need(len(nodes)==1,'one source assignment '+name);return nodes[0]
def span(b,node):
 lines=b.splitlines(keepends=True);return sum(map(len,lines[:node.lineno-1]))+node.col_offset,sum(map(len,lines[:node.end_lineno-1]))+node.end_col_offset
def definitions(b):
 return {n.name:b[slice(*span(b,n))]for n in ast.parse(b).body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef,ast.ClassDef))}
def replace_assignments(b,values):
 edits=[]
 for name,value in values.items():
  n=assignment(b,name).value;a,z=span(b,n);edits.append((a,z,repr(value).encode()))
 out=b
 for a,z,value in sorted(edits,reverse=True):out=out[:a]+value+out[z:]
 need(same(definitions(b),definitions(out)),'all original function/class bytes conserved')
 def skeleton(raw):
  edits=[]
  for name in values:
   a,z=span(raw,assignment(raw,name).value);edits.append((a,z,('<'+name+'>').encode()))
  for a,z,v in sorted(edits,reverse=True):raw=raw[:a]+v+raw[z:]
  return raw
 need(skeleton(b)==skeleton(out),'only declared top-level assignment values changed')
 for name,value in values.items():need(same(ast.literal_eval(assignment(out,name).value),value),'exact retarget literal '+name)
 return out

def choices(m):
 old=m.doc(FIXED['old_proposal']);choice=m.doc(FIXED['choice']);companion=m.doc(FIXED['companion'])
 need(choice['schema']=='promotion_v13_D12_root_source_path_choice_v1'and choice['issuer']=='root'and choice['source_only_path_choice']is True,'actual fixed root five-role choice')
 need(choice['baseline_proposal']==FIXED['old_proposal']and choice['chosen_selection_directory']==D12,'root choice exact baseline/selection')
 need(set(choice['changed_capture_roles'])=={'ATTEMPT','BINDING','REQUEST','RUNNER_REVIEW','SELF'}and len(choice['changed_capture_roles'])==5,'exact five changed capture roles')
 need(choice['other_boundary_writer_and_DEST_paths_preserved']is True and same(choice['paths']['boundary'],old['paths']['boundary'])and same(choice['paths']['writer'],old['paths']['writer']),'all boundary and writer paths retained')
 need(set(choice['paths']['capture'])==set(old['paths']['capture'])and choice['paths']['capture']['DEST']==old['paths']['capture']['DEST'],'capture destination and path schema retained')
 need(companion['schema']=='promotion_v13_D12_root_capture_companion_path_choice_v1'and companion['issuer']=='root'and companion['five_role_path_choice']==FIXED['choice']and companion['source_only_path_choice']is True,'actual root companion choice')
 need(companion['frozen_follow_on_plan']==choice['frozen_follow_on_plan'],'same frozen follow-on path plan')
 for d in (choice,companion):
  false(d);need(d['runtime_admission']is False and d['path_absence_or_reservation_observed']is False,'path choice grants no runtime or absence authority')
 need(choice['canonical_proposal_written']is False and companion['canonical_control_or_contract_written']is False,'historical source path choices did not place controls')
 for values in choice['paths'].values():
  for p in values.values():path(p)
 path(companion['ROOT_LAUNCH']);path(companion['ACCEPTANCE_CONTRACT'])
 return choice,companion

def forbidden(choice,companion,stage):
 c=choice['paths']['capture'];exact={c['BINDING'],D12+'/history-selection.json',c['REQUEST'],c['RUNNER_REVIEW'],CAPTURE_BUILDER,KNOWN,companion['ACCEPTANCE_CONTRACT']}
 prefixes=[c['ATTEMPT'],str(PurePosixPath(c['SELF']).parent),companion['ROOT_LAUNCH'],D12+'/source-resolution-observation-v1']
 if stage=='binder':exact.add(BINDER)
 return exact,prefixes
def not_output(p,blocked):
 exact,prefixes=blocked;need(p not in exact and not any(p==q or p.startswith(q+'/')for q in prefixes),'no generated/dependent output source reference')
def clearance(m,root_ref,peer_ref,source_ref,blocked,expected_peer_map=None):
 rp,rh=descriptor(root_ref);pp,ph=descriptor(peer_ref);sp,sh=descriptor(source_ref)
 need(PurePosixPath(rp).suffix==PurePosixPath(pp).suffix=='.json'and len({rp,pp,sp})==3,'distinct typed source review roles')
 for p in (rp,pp,sp):not_output(p,blocked)
 root=m.doc(root_ref);peer=m.doc(peer_ref);m.raw(source_ref)
 need(root['issuer']=='root'and same(root['independent_source_review'],peer_ref),'exact current source root/peer join')
 for name,d,own in [('root',root,rp),('peer',peer,pp)]:
  need(d['source_review_passed']is True and type(d['blocking_findings'])is list and d['blocking_findings']==[],'passed source-only component review');false(d)
  if 'runtime_admission'in d:need(d['runtime_admission']is False,'source review cannot admit runtime')
  pins=d['checked_files'];need(type(pins)is dict and 0<len(pins)<=16384 and pins.get(sp)==sh,'exact component source in checked map')
  need(own not in pins and (name!='peer'or rp not in pins),'no source review self/root-peer cycle')
  for p,h in pins.items():not_output(p,blocked);m.claim(p,h)
 utc(root['recorded_utc'])
 if 'recorded_utc'in peer:utc(peer['recorded_utc'])
 if expected_peer_map is not None:
  need(same(peer['checked_files'],expected_peer_map),'complete exact materializer source peer map')
  need(same(root['checked_files'],{**expected_peer_map,pp:ph}),'complete exact materializer source root map')
 return root,peer

def binder_parameters(p):
 need(type(p)is dict and set(p)=={'schema','driver','driver_root','driver_peer',*FALSE},'closed D12 binder-source parameters')
 need(p['schema']=='promotion_v13_D12_binder_source_retarget_parameters_v1','D12 binder-source schema');false(p)
 descriptor(p['driver'],DRIVER);descriptor(p['driver_root']);descriptor(p['driver_peer'])
def derive_binder(p,m):
 binder_parameters(p);choice,companion=choices(m)
 clearance(m,p['driver_root'],p['driver_peer'],p['driver'],forbidden(choice,companion,'binder'))
 baseline=m.raw(FIXED['binder']);need(len(definitions(baseline))==15,'fixed binder fifteen definitions')
 source=replace_assignments(baseline,{'D':D12,'DRIVER':copy.deepcopy(p['driver'])})
 need(ast.literal_eval(assignment(source,'SESSIONS').value)==[72360,87689,35992,None,46479,73700,64642,70628,20696,42707,46293,48634,87576],'unchanged thirteen ordinary sessions')
 return source,choice,companion
def report(m,files,changes):
 return {'schema':'promotion_v13_D12_pure_source_retarget_conservation_v1','held_files':{p:{'path':p,'sha256':sha(b),'bytes':len(b)}for p,b in sorted(files.items())},'checked_source_metadata':dict(sorted(m.checked.items())),'declared_review_map_claim_count':len(m.declared),'changes':changes,'declared_map_leaves_recursively_read':False,'binding_or_history_generation_called':False,'capture_packet_build_called':False,'operational_source_imported_or_executed':False,'canonical_sources_or_controls_written':False,'root_assertion_or_timestamp_or_session_issued':False,'runtime_admission':False,**FALSE}
def build_binder(parameters,authenticated_metadata):
 m=Metadata(authenticated_metadata);source,choice,companion=derive_binder(parameters,m);files={BINDER:source}
 return files,report(m,files,{'binder_assignments':['D','DRIVER'],'unchanged_binder_definitions':15,'ordinary_jobs':13})
def build_capture_builder(parameters,authenticated_metadata):
 p=parameters;need(type(p)is dict and set(p)=={'schema','binder_parameters','binder','binder_root','binder_peer','path_proposal','materializer_root','materializer_peer',*FALSE},'closed D12 capture-builder source parameters')
 need(p['schema']=='promotion_v13_D12_capture_builder_retarget_parameters_v1','D12 capture-builder source schema');false(p)
 descriptor(p['binder'],BINDER);descriptor(p['binder_root']);descriptor(p['binder_peer']);descriptor(p['materializer_root'],MAT_ROOT);descriptor(p['materializer_peer'],MAT_PEER)
 m=Metadata(authenticated_metadata);binder,choice,companion=derive_binder(p['binder_parameters'],m)
 need(m.raw(p['binder'])==binder,'actual binder bytes equal pure source retarget')
 blocked=forbidden(choice,companion,'capture');clearance(m,p['binder_root'],p['binder_peer'],p['binder'],blocked)
 descriptor(p['path_proposal'],choice['chosen_proposal_path']);not_output(p['path_proposal']['path'],blocked);proposal=m.doc(p['path_proposal'])
 need(proposal['schema']=='promotion_v13_root_downstream_path_proposal_v1'and proposal['source_only']is True and same(proposal['paths'],choice['paths']),'exact actual root chosen paths in proposal');false(proposal)
 need(proposal['existing_path_collisions']is proposal['physical_selection_descriptor']is None and proposal['lexical_absence_observed_now_not_reservation_or_runtime_scan']is False,'proposal retains no absence or physical selection claim')
 mat=m.raw(MAT);sources=ast.literal_eval(assignment(mat,'SOURCES').value)
 need(type(sources)is dict and len(sources)==27,'exact MAT9 source role domain')
 required={MAT['path']:MAT['sha256']}
 for value in sources.values():
  need(type(value)is tuple and len(value)==2,'exact MAT source literal role');q,h=value;descriptor({'path':q,'sha256':h});need(q not in required or required[q]==h,'no MAT role hash conflict');required[q]=h
 need(len(required)==28,'exact materializer28 source closure')
 root,peer=clearance(m,p['materializer_root'],p['materializer_peer'],MAT,blocked,required);utc(peer['recorded_utc'])
 need(root['schema']=='persistent_string_promotion_boundary_builder_root_source_review_v8'and peer['schema']=='persistent_string_promotion_boundary_builder_independent_source_review_v8','exact retained MAT source-clearance semantic schemas')
 need(same(root['source'],MAT)and same(peer['source'],MAT),'MAT reviews bind the exact current materializer source descriptor')
 need(root['compiler_launch_authorized']is peer['compiler_launch_authorized']is False and root['gate_issued']is root['actual_full_preparation_accepted']is False,'MAT source clearances grant no compiler/gate/preparation authority')
 old_known=m.doc(FIXED['known']);known=copy.deepcopy(old_known)
 updates={'materializer':MAT,'materializer_root_review':p['materializer_root'],'materializer_peer_review':p['materializer_peer']}
 known['dependencies'].update(copy.deepcopy(updates))
 need(set(known)==set(old_known)and all(same(known[k],old_known[k])for k in known if k!='dependencies'),'all unrelated parameter fields conserved')
 need(set(known['dependencies'])==set(old_known['dependencies'])and all(same(known['dependencies'][k],old_known['dependencies'][k])for k in old_known['dependencies']if k not in updates),'only three MAT dependency descriptors retargeted')
 need(known['dependencies']['physical_selection']is None and known['held_source_only']is True,'physical selection remains inert pending runtime wrapper override');false(known)
 known_raw=encode(known);m.raw(FIXED['downstream'])
 baseline=m.raw(FIXED['capture']);fixed=ast.literal_eval(assignment(baseline,'FIXED').value);old_fixed=copy.deepcopy(fixed)
 fixed.update(binder=copy.deepcopy(p['binder']),binder_peer=copy.deepcopy(p['binder_peer']),known_parameters={'path':KNOWN,'sha256':sha(known_raw)},path_proposal=copy.deepcopy(p['path_proposal']))
 need(set(fixed)==set(old_fixed)and all(same(fixed[k],old_fixed[k])for k in fixed if k not in {'binder','binder_peer','known_parameters','path_proposal'}),'all other capture component pins unchanged')
 need(fixed['downstream']==FIXED['downstream']and old_fixed['known_parameters']==FIXED['known'],'unchanged generic downstream source and exact known-parameter baseline')
 need(len(definitions(baseline))==14,'fixed capture fourteen definitions')
 source=replace_assignments(baseline,{'D':D12,'CAPTURE':str(PurePosixPath(choice['paths']['capture']['SELF']).parent),'ROOT_LAUNCH':companion['ROOT_LAUNCH'],'ACCEPTANCE_CONTRACT':companion['ACCEPTANCE_CONTRACT'],'FIXED':fixed})
 files={KNOWN:known_raw,CAPTURE_BUILDER:source}
 return files,report(m,files,{'capture_assignments':['D','CAPTURE','ROOT_LAUNCH','ACCEPTANCE_CONTRACT','FIXED'],'capture_FIXED_entries':['binder','binder_peer','known_parameters','path_proposal'],'known_parameter_dependency_entries':sorted(updates),'unchanged_capture_definitions':14,'unchanged_binder_definitions':15,'ordinary_jobs':13,'full11_and_closed24_predicates_conserved':True,'generic_downstream_source_unchanged':True})

def pending_parameters():
 b={'schema':'promotion_v13_D12_binder_source_retarget_parameters_v1','driver':{'path':DRIVER,'sha256':None},'driver_root':None,'driver_peer':None,**FALSE}
 c={'schema':'promotion_v13_D12_capture_builder_retarget_parameters_v1','binder_parameters':copy.deepcopy(b),'binder':{'path':BINDER,'sha256':None},'binder_root':None,'binder_peer':None,'path_proposal':{'path':E+'/persistent-string-promotion-v13-root-path-proposal-v3/paths.json','sha256':None},'materializer_root':{'path':MAT_ROOT,'sha256':None},'materializer_peer':{'path':MAT_PEER,'sha256':None},**FALSE}
 return {'binder':b,'capture_builder':c}
