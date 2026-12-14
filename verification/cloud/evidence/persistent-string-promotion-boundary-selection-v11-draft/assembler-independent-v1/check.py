"""Authenticate the actual three placed static outputs; no runtime activation."""
import ast,builtins,hashlib,io,json,os
from pathlib import Path
from unittest.mock import patch
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
D=E/'persistent-string-promotion-boundary-selection-v11-draft';HERE=D/'assembler-independent-v1'
GEN=E/'persistent-string-promotion-v13-next-selection-root-static-v1'
OFF=E/'persistent-string-promotion-v13-next-selection-independent-v1'
AUTHOR=E/'persistent-string-promotion-v13-next-selection-source-v1'
FALSE={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
EXPECTED={str(D/'assembler-source-v1/planner.draft04.py'):('0c95c3390961da7f48e3a834e537045e5857fa5d5e60218e5d4d471ba5cf7194',9830),str(D/'configuration.pending.json'):('de5e71e94ab02069aefc9642f0f11cbe37ea40c416f358431ac830fe10e9a865',16541),str(E/'persistent-string-promotion-v13-root-path-proposal-v2/paths.json'):('55b15c2509667ad54756b9e52658a78af765204175220d85989c4dcbb7e06028',4130)}
observed={};checks=[]
def sha(raw):return hashlib.sha256(raw).hexdigest()
def enc(v):return (json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def ck(v,label):
 if not v:raise AssertionError(label)
 checks.append(label)
def read(path,h):
 p=str(path);ck(p.startswith(str(C)+'/'),'source metadata domain '+p)
 raw=Path(p).read_bytes();ck(sha(raw)==h,'exact source metadata SHA256 '+p)
 ck(p not in observed or observed[p]==h,'source metadata consistency '+p);observed[p]=h;return raw
def ref(path,h):return {'path':str(path),'sha256':h}
def deny(*a,**k):raise AssertionError('pure derivation attempted filesystem/process observation')
offline_ref=ref(OFF/'manifest.json','c72d766750e3e17960c6fb6c04349522a69c6b3ab8fc4824165508e30eabcdd0')
offline=json.loads(read(offline_ref['path'],offline_ref['sha256']))
old_review=json.loads(read(OFF/'review-static.json','c00b9af380883cfd02a6e945fd1dce81e9d241b0f57883e18887a4a85b94fe37'))
ck(offline['source_review_passed']is True and offline['blocking_findings']==[] and offline['concrete_planner_clearance_issued']is False,'separate offline builder review is positive without concrete authority')
ck(old_review['check_count']==381 and old_review['semantic_rejection_count']==61 and old_review['finite_old15714_monotonicity_verified']is True,'bind completed independent finite/conservation audit')
generation_ref=ref(GEN/'source-generation.json','61941449e7054d5351e163440e8bff209d9a61903ea3ef4b82a2df49d1f1379b')
generation=json.loads(read(generation_ref['path'],generation_ref['sha256']))
ck(generation['actual_placement_completed']is True and generation['actual_selection_or_payload_capture_executed']is False and generation['concrete_planner_clearance_issued']is False,'root actually placed sources without capture or concrete clearance')
root_ref=generation['root_source_clearance']
ck(root_ref==ref(C/'persistent-string-promotion-v13-retry-static-root-source-review-v1.json','04efcb874fe529c9e16600a433c7f75c3cb0c281a0eda733aa09599098645e3b'),'exact root generic source clearance')
root=json.loads(read(root_ref['path'],root_ref['sha256']))
ck(root['issuer']=='root' and root['source_review_passed']is True and root['blocking_findings']==[] and all(root[k]is False for k in FALSE),'root generic clearance is source-only')
active={p:h for p,(h,n) in EXPECTED.items()}
ck(generation['actual_placed_files']=={p:ref(p,h)for p,h in active.items()},'root placement names exactly the three actual pins')
ck(old_review['proposed_active_concrete_planner_checked_files']==active,'three actual pins match separately proposed active map')
actual={p:read(p,h)for p,(h,n) in EXPECTED.items()}
for p,(h,n) in EXPECTED.items():ck(len(actual[p])==n,'actual source byte length '+p)
source_ref=generation['source']
ck(source_ref==offline['source']==old_review['source'] and source_ref['sha256']=='695e35f4caaa3fe43a9dd710ccc212c19ff1c2ff901013a59a1bea705dae10f7','one selected pure source across root and independent records')
source=read(source_ref['path'],source_ref['sha256']);ns={'__name__':'concrete_review_pure_builder'}
exec(compile(source,source_ref['path'],'exec'),ns)
required={'plan','final_plan','configuration','declaration','template','proposal','freeze','planner'}
metadata={ns['FIXED'][k]['path']:read(ns['FIXED'][k]['path'],ns['FIXED'][k]['sha256'])for k in required}
with patch.object(builtins,'open',deny),patch.object(io,'open',deny),patch.object(os,'stat',deny),patch.object(os,'lstat',deny),patch.object(os,'system',deny),patch.object(os,'fork',deny):
 held,conservation=ns['build_static'](metadata)
ck(held==actual,'all actual placed source bytes equal rederived held buffers')
ck(conservation==generation['conservation'],'exact pure conservation record agrees with root placement')
template=json.loads(actual[str(D/'configuration.pending.json')]);proposal=json.loads(actual[str(E/'persistent-string-promotion-v13-root-path-proposal-v2/paths.json')])
oldtemplate=json.loads(metadata[ns['FIXED']['template']['path']]);plan=json.loads(metadata[ns['FIXED']['plan']['path']])
ck(len(template['pending_pre_selection_descriptors'])==6 and all(v is None for v in template['pending_pre_selection_descriptors'].values()),'six actual source/role slots remain pending')
ck(template['history']==oldtemplate['history']=={'authoritative_history_issued':False,'controls':68,'genuine_null_session_preserved':True,'jobs':13,'leaders':704},'history13 remains exact and failed capture stays separate')
ck(template['phase_equations']==oldtemplate['phase_equations'] and template['limits']==oldtemplate['limits'],'H/K/R equations and all limits preserved')
ck(template['explicit_source_map_closures']==oldtemplate['explicit_source_map_closures']+plan['retain_old_planner_shallow_maps'],'all original shallow rows and exact old74/78 maps retained')
ck(all(template['known_source_anchors'][k]==v for k,v in plan['retain_old_selected_authority_aliases'].items()),'all six predecessor aliases retained')
ck(template['known_source_anchors']['syntax_candidate_freeze']==ns['FIXED']['freeze'],'required freeze explicitly selected by recipe')
ck(proposal['lexical_absence_observed_now_not_reservation_or_runtime_scan']is False and proposal['existing_path_collisions']is None,'actual proposal does not invent a new absence census')
planner_path=str(D/'assembler-source-v1/planner.draft04.py')
oldraw=metadata[ns['FIXED']['planner']['path']];newraw=actual[planner_path]
oldtree,newtree=ast.parse(oldraw),ast.parse(newraw)
def assignment(tree):return [n for n in tree.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='TEMPLATE']
ck(len(assignment(oldtree))==len(assignment(newtree))==1,'unique old/new planner TEMPLATE assignment')
oldnode,newnode=assignment(oldtree)[0],assignment(newtree)[0]
ck(ast.literal_eval(newnode.value)==ref(D/'configuration.pending.json',active[str(D/'configuration.pending.json')]),'actual planner pins exact actual template')
def span(raw,node):
 lines=raw.splitlines(keepends=True);return sum(map(len,lines[:node.lineno-1]))+node.col_offset,sum(map(len,lines[:node.end_lineno-1]))+node.end_col_offset
a,b=span(oldraw,oldnode.value);c,d=span(newraw,newnode.value)
ck(oldraw[:a]==newraw[:c] and oldraw[b:]==newraw[d:],'actual planner preserves every byte outside TEMPLATE value')
oldnode.value=ast.Constant(value='reviewed-slot');newnode.value=ast.Constant(value='reviewed-slot')
ck(ast.dump(oldtree,include_attributes=False)==ast.dump(newtree,include_attributes=False),'actual planner preserves all other AST')
ck(len(active)==3 and str(HERE/'review.json')not in active and all(p not in active for p in observed if p not in EXPECTED),'active map contains no peer self pin or offline audit inventory')
check_report={'schema':'promotion_v13_concrete_retry_planner_source_checks_v1','source_review_passed':True,'blocking_findings':[],'checks':checks,'check_count':len(checks),'actual_source_checks':dict(sorted(active.items())),'offline_checked_source_metadata':dict(sorted(observed.items())),'root_generation':generation_ref,'offline_builder_review':offline_ref,'source_only':True,'actual_runtime_or_payload_operations_performed':False,**FALSE}
check_raw=enc(check_report)
with (HERE/'checks.json').open('xb')as f:f.write(check_raw)
review={'schema':'promotion_v13_concrete_retry_planner_independent_source_review_v1','issuer':'independent-source-review-agent','source_review_passed':True,'blocking_findings':[],'source':ref(planner_path,active[planner_path]),'checked_files':dict(sorted(active.items())),'checked_file_count':3,'offline_builder_audit':offline_ref,'offline_concrete_checks':ref(HERE/'checks.json',sha(check_raw)),'actual_root_source_generation':generation_ref,'actual_placed_sources_reauthenticated':True,'all_non_template_planner_source_bytes_conserved':True,'pending_static_authority_slots':6,'all_pending_static_authority_slots_NULL':True,'old15714_monotonicity_recipe_independently_reviewed':True,'mandatory_freeze_explicitly_selected':True,'ordinary_history_jobs':13,'initial_SC_reserves_H_only':True,'later_U_K_R_admission_remains_required':True,'current_role_contract_or_selection_or_binding_issued':False,'source_only':True,'scope':'Concrete three-output planner source clearance only. Offline audit references do not expand checked_files. No current payload, absence, runtime admission or proof acceptance is supplied.',**FALSE}
raw=enc(review)
with (HERE/'review.json').open('xb')as f:f.write(raw)
print(json.dumps({'review':str(HERE/'review.json'),'sha256':sha(raw),'bytes':len(raw),'check_count':len(checks),'checked_file_count':len(active),'checks_sha256':sha(check_raw),'source_only':True,**FALSE},sort_keys=True))
