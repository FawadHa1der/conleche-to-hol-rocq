"""Independent old-selection conservation analysis; no new planner execution."""
import ast,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
P=E/'persistent-string-promotion-v13-next-capture-path-plan-v1';D=E/'persistent-string-promotion-boundary-selection-v10-draft';O=Path(__file__).parent
checked={};checks=[]
def ck(label,value):
 assert value,label
 checks.append(label)
def read(p,h=None):
 p=Path(p);ck('ordinary fixed source metadata '+str(p),p.is_relative_to(C)and p.is_file()and not p.is_symlink());b=p.read_bytes();ck('bounded source metadata '+str(p),len(b)<16*2**20)
 sha=hashlib.sha256(b).hexdigest();ck('exact source metadata digest '+str(p),h is None or h==sha);checked[str(p)]=sha;return b
def doc(p,h=None):return json.loads(read(p,h))
def descriptor(d):return d['path'],d['sha256']
def merge(out,addition,label):
 ck('explicit finite mapping '+label,type(addition)is dict)
 ck('conflict-free addition '+label,all(p not in out or out[p]==h for p,h in addition.items()))
 out.update(addition)
def anchors(out,values,label):merge(out,{v['path']:v['sha256']for v in values},label)
def closure(row):
 j=doc(*descriptor(row['descriptor']));ck('clearance '+row['role'],j[row['required_pass_field']]is True and j.get('blocking_findings',[])==[]and j['proof_acceptance']is j['full_port_complete']is False)
 m=j[row['field']];ck('exact shallow count '+row['role'],len(m)==row['declared_count']);return m
def enc(v):return(json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
ck('isolated bytecode-free analysis',sys.flags.isolated and sys.dont_write_bytecode)
plan=doc(P/'path-plan.json','750cdd94e78659ca65879b6670691369e26ad991d4ee2a1d74f4d749fb7fb7f8')
resolved=doc(D/'source-resolution-observation-v1/configuration.resolved.json','db52b0893ae3736140289e46289ffe04c79aad41267f31a039e0a91178c9d35d')
template=doc(D/'configuration.pending.json','7b56cdd71f7bca1eaf3a38c0d42bacf1ee6aae9249f89eb227c17b9863e2b772')
declaration_path=D/'source-resolution-observation-v1/declaration.json';declared=doc(declaration_path,'9bf8e5511c451c00be6143ba69927498a30493ff12f9e69336b184ccae0295dd')
known=resolved['known_source_anchors'];pending=resolved['pending_pre_selection_descriptors'];projection=doc(*descriptor(known['base_projection']))
ck('fixed config outside pending unchanged',{k:v for k,v in resolved.items()if k!='pending_pre_selection_descriptors'}=={k:v for k,v in template.items()if k!='pending_pre_selection_descriptors'})
old={};merge(old,projection['physical_input_refs'],'projection15311');anchors(old,known.values(),'oldknown');anchors(old,pending.values(),'oldpending')
old_shallow=[]
for row in resolved['explicit_source_map_closures']:
 m=closure(row);old_shallow.append((row,m));merge(old,m,row['role'])
pending_maps={}
for role in ['downstream_component_peer','downstream_component_root','selection_assembler_source_peer','selection_assembler_source_root']:
 j=doc(*descriptor(pending[role]));ck('pending positive source clearance '+role,j['source_review_passed']is True and j['blocking_findings']==[]and j['proof_acceptance']is j['full_port_complete']is False)
 pending_maps[role]=j['checked_files'];merge(old,j['checked_files'],role)
merge(old,{str(D/'configuration.pending.json'):checked[str(D/'configuration.pending.json')]},'oldtemplate')
ck('independent oldSC exact reconstruction',len(old)==15714 and old==declared['input_refs'])
ck('old declaration not self-selected',str(declaration_path)not in old)
aliases=plan['retain_old_selected_authority_aliases'];ck('exact six historical authority aliases',set(aliases)=={'previous_path_proposal','previous_role_static_contract','previous_selection_assembler_source','previous_selection_assembler_source_peer','previous_selection_assembler_source_root','previous_selection_contract'})
mapping={'previous_path_proposal':known['root_paths_proposal'],'previous_role_static_contract':pending['role_specific_pre_selection_static_contract'],'previous_selection_assembler_source':pending['selection_assembler_source'],'previous_selection_assembler_source_peer':pending['selection_assembler_source_peer'],'previous_selection_assembler_source_root':pending['selection_assembler_source_root'],'previous_selection_contract':{'path':str(D/'configuration.pending.json'),'sha256':checked[str(D/'configuration.pending.json')]}}
ck('aliases preserve exact displaced old static descriptors',aliases==mapping)
for d in aliases.values():read(*descriptor(d));ck('every alias was oldSC input',old.get(d['path'])==d['sha256'])
# Reconstruct the retained component of the proposed new union without inventing
# any new template/proposal/source/peer/root descriptor or writing a new map.
retained={};merge(retained,projection['physical_input_refs'],'retained base')
anchors(retained,[v for k,v in known.items()if k!='root_paths_proposal'],'retained unchanged known')
anchors(retained,aliases.values(),'retained six aliases')
for row,m in old_shallow:merge(retained,m,'retained original shallow '+row['role'])
for role in ['downstream_component_peer','downstream_component_root']:
 anchors(retained,[pending[role]],'retained downstream descriptor '+role);merge(retained,pending_maps[role],'retained downstream map '+role)
ck('unchanged downstream shallow counts',len(pending_maps['downstream_component_peer'])==49 and len(pending_maps['downstream_component_root'])==51)
rows=plan['retain_old_planner_shallow_maps'];ck('two old planner shallow maps',len(rows)==2)
for row in rows:
 role=row['role'].removeprefix('previous_');ck('old planner alias row matches exact role',row['descriptor']==aliases[row['role']]and role in pending_maps)
 m=closure(row);ck('exact predecessor planner map preserved',m==pending_maps[role]);merge(retained,m,'retained predecessor '+role)
ck('old planner74/78 count',sorted(row['declared_count']for row in rows)==[74,78])
ck('proposed retained subunion equals all oldSC pairs',retained==old)
freeze=plan['mandatory_direct_input'];freeze_raw=read(freeze['path'],freeze['sha256'])
ck('missing freeze exact937 bytes',len(freeze_raw)==freeze['bytes']==937)
ck('freeze is additional to oldSC',freeze['path']not in retained)
merge(retained,{freeze['path']:freeze['sha256']},'mandatory freeze')
ck('necessary count lower bound15715',len(retained)==plan['required_minimum_with_freeze_before_new_static_controls']['paths']==15715)
ck('prior byte census plus literal leaf only',1879111469+937==plan['required_minimum_with_freeze_before_new_static_controls']['bytes']==1879112406)
ck('new initial declaration provenance not forced into selection',str(declaration_path)not in retained)
planner=read(D/'assembler-source-v1/planner.draft03.py','ec1c0319b1aae65a35e3ceec885f41b9029b7db0fe7a5ef22247b96f13afc917').decode()
for token in ["template=doc(TEMPLATE)","for value in known.values():raw(value)","for row in configuration['explicit_source_map_closures']:","_need(row['descriptor']==known[row['role']]and row['field']=='checked_files'","_merge(pins,origins,{TEMPLATE['path']:TEMPLATE['sha256']}"]:
 ck('unchanged generic planner supports proposal '+token,token in planner)
proposal=doc(*descriptor(known['root_paths_proposal']))
changes=plan['proposed_capture_path_changes']
ck('exact five capture-only path changes',set(changes)=={'SELF','RUNNER_REVIEW','REQUEST','BINDING','ATTEMPT'})
ck('every changed old path equals prior proposal',all(row['old']==proposal['paths']['capture'][k]for k,row in changes.items()))
ck('capture destination unchanged',plan['proposed_capture_destination']==proposal['paths']['capture']['DEST'])
ck('all boundary and writer paths unchanged',plan['unchanged_boundary_and_writer_paths']=={**proposal['paths']['boundary'],'writer':proposal['paths']['writer']})
ck('new proposal not final selection/admission',plan['minimum_is_not_new_selection_or_admission']is True and plan['generation_executed']is False and plan['runtime_admission']is False)
ck('all required future count/byte work explicit',any('new static' in x for x in plan['configuration_changes'])and any('closure audit' in x for x in plan['required_before_retry']))
record={'schema':'promotion_v13_next_capture_selection_plan_independent_review_v1','reviewer':'/root/control_actual_recovery/actual_verifier_peer','plan':{'path':str(P/'path-plan.json'),'sha256':checked[str(P/'path-plan.json')]},'checked_source_metadata':dict(sorted(checked.items())),'source_plan_review_passed':True,'blocking_findings':[],'check_count':len(checks),'checks':checks,'oldSC_reconstructed_count':15714,'retained_new_union_without_new_static_descriptors_equals_oldSC':True,'six_historical_authority_aliases_exact':True,'retained_predecessor_planner_shallow_counts':[74,78],'retained_unchanged_downstream_shallow_counts':[49,51],'syntax_freeze_new_bytes':937,'necessary_count_before_new_static_controls':15715,'necessary_bytes_using_old_census_before_new_static_controls':1879112406,'old_declaration_bytes_self_selected':False,
 'review_scope':'Set/hash conservation of the source-only proposed plan. The new pending template, proposal, current planner/source/peer/root/static contract and corresponding driver/binder/capture adapters do not exist in this analysis. Their hashes, counts and actual sizes remain future obligations.',
 'minimum_adapter_comment':'Existing known-anchor and named shallow-map mechanisms are sufficient for these conservative additions. TEMPLATE/driver/binder/capture fixed references still need individually reviewed new immutable copies and descriptor joins; this analysis grants no unreviewed generated-source equivalence.',
 'remaining_obligations':['Finish the complete direct-reader closure audit; the937-byte missing input is not a completeness claim.','Prove the actual new declaration contains every old path/hash and all new required authority/consumer inputs.','Count all new template/proposal/source/review/control bytes and remeasure the selected census; the1879112406 figure is only old census plus the one known new leaf.','Retain failed v10 evidence without inserting capture47763 into the13 ordinary proof/audit/archive jobs.','Preserve fresh attempt paths and runtime absent(DEST) checks; this review performs no destination absence check.'],
 'new_configuration_or_selection_emitted':False,'generator_or_runtime_consumer_executed':False,'current_payload_read_or_statted':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(O/'review-v2.json').open('xb')as f:f.write(enc(record))
print(json.dumps({'review':str(O/'review-v2.json'),'sha256':hashlib.sha256(enc(record)).hexdigest(),'checks':len(checks),'source_metadata_files':len(checked),'oldSC':15714,'necessary_plus_freeze':15715,'full_port_complete':False},sort_keys=True))
