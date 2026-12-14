"""Review actual binder source and finite required metadata, without binding execution."""
import ast,builtins,hashlib,io,json,os
from pathlib import Path
from unittest.mock import patch
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';D=E/'persistent-string-promotion-boundary-selection-v11-draft'
H=D/'binding-independent-v1';G=E/'persistent-string-promotion-v13-next-selection-root-binder-v1';P=E/'persistent-string-promotion-v13-next-selection-staged-independent-v1/binder-capture-peer-v1'
F={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
BINDER={'path':str(D/'binding-source-v1/build.draft03.py'),'sha256':'696e84ba4202865adad464440e4106569b1c73800689235f6660ba5b0908ba5b'}
GEN={'path':str(G/'source-generation.json'),'sha256':'9f919f2435472523e6b14ba75f885d8358ee6c37ebe458439a6feb06cd866067'}
OFF={'path':str(P/'manifest.json'),'sha256':'d6039b82401e69474d6aecc1706ef96fef3dccafb338707bb6366b5970e573f5'}
RECEIPT={'path':'/workspace/.proof-native/hol-remaining100-success-portable-jobs-v1/20261210T193131-f8900a0be951401b86b5876538ddcc53/receipt.json','sha256':'44dd063a918cc1e5935c83691cf2aff100ac5c40d34c3f5d51041d56856aafb9'}
pins={};checks=[]
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(v):return (json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def ck(v,s):
 if not v:raise AssertionError(s)
 checks.append(s)
def read(ref):
 p,h=ref['path'],ref['sha256'];ck(p.startswith(str(C)+'/')or ref==RECEIPT,'finite source metadata read domain '+p);b=Path(p).read_bytes();ck(sha(b)==h,'exact source metadata hash '+p);ck(p not in pins or pins[p]==h,'one source metadata hash '+p);pins[p]=h;return b
def deny(*a,**k):raise AssertionError('pure source generator invoked external observation')
offline=json.loads(read(OFF));review=json.loads(read({'path':str(P/'review.json'),'sha256':'cc88a46272606e0583c3bf14078eee186aa598a46614771b60ff325d64fcdd3f'}))
ck(review['scoped_source_review_passed']is True and review['blocking_findings']==[] and set(review['scope_apis'])=={'build_binder','build_capture_builder'},'exact positive generic binder/capture scope')
ck(review['check_count']==202 and review['semantic_rejection_count']==149 and review['concrete_binder_clearance_issued']is False,'generic source boundary review is distinct from actual binder review')
generation=json.loads(read(GEN));ck(generation['actual_placement_completed']is True and generation['binding_or_capture_executed']is False and generation['concrete_binder_clearance_issued']is False,'root placement does not imply binding execution')
ck(generation['actual_placed_source']==BINDER,'root actual binder source identity')
root_ref=generation['root_transform_source_clearance'];ck(root_ref=={'path':str(C/'persistent-string-promotion-v13-retry-binder-capture-transform-root-source-review-v1.json'),'sha256':'79795b59eb9baba19ffdecced2ee4078ad6ff42a504a29f5bba609d99bd2ecae'},'exact root generic transform clearance')
root=json.loads(read(root_ref));ck(root['issuer']=='root'and root['scoped_source_review_passed']is True and root['blocking_findings']==[] and all(root[k]is False for k in F),'root transform review is source-only')
ck(set(root['scope_apis'])=={'build_binder','build_capture_builder'} and root['excluded_apis']==['validate_resolved_declaration'] and root['independent_scoped_review']=={'path':str(P/'review.json'),'sha256':'cc88a46272606e0583c3bf14078eee186aa598a46614771b60ff325d64fcdd3f'} and root['source']==review['selected_source'],'exact generic root/peer scoped API join')
params=json.loads(read(generation['parameters']));ck(params==generation['conservation']['parameters'],'exact concrete nested stage parameters')
source=read(review['selected_source']);ck(review['selected_source']['sha256']=='087c1d68b99a85766c0a03f0abae0d74f4e6f92575b2f3df120d132851fd9903','exact scoped reviewed generator source')
ns={'__name__':'concrete_binder_pure_source_generator'};exec(compile(source,review['selected_source']['path'],'exec'),ns)
expected={ns['FIXED'][k]['path']for k in ('plan','final_plan','configuration','declaration','template','proposal','freeze','planner','driver','binder')}|{ns['TARGETS'][k]for k in ('proposal','template','planner','driver')}|{params['driver_parameters'][k]['path']for k in ('planner_root','planner_peer')}|{params[k]['path']for k in ('driver_root','driver_peer')}
declared=generation['conservation']['checked_source_metadata'];ck(set(declared)==expected and len(expected)==18,'exact finite eighteen source generation inputs')
metadata={p:read({'path':p,'sha256':h})for p,h in declared.items()}
with patch.object(builtins,'open',deny),patch.object(io,'open',deny),patch.object(os,'stat',deny),patch.object(os,'lstat',deny),patch.object(os,'system',deny),patch.object(os,'fork',deny):held,conservation=ns['build_binder'](params,metadata)
actual=read(BINDER);ck(len(actual)==20143,'actual binder exact20143bytes');ck(held=={BINDER['path']:actual},'actual binder equals rederived held source bytes');ck(conservation==generation['conservation'],'root and independent pure source conservation agree')
ck(review['source_conservation']['binder']['held_buffer']==BINDER,'actual binder equals independently tested buffer')
old=metadata[ns['FIXED']['binder']['path']];ot,nt=ast.parse(old),ast.parse(actual)
def assigns(tree):return {n.targets[0].id:n for n in tree.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
oa,na=assigns(ot),assigns(nt);slots={'D','DRIVER'}
driver={'path':str(D/'selection-resolution-source-v1/resolve.draft04.py'),'sha256':'780033058be9a5faf693717368a776219128c70451ef03b721004fde85845c0d'}
ck(ast.literal_eval(na['D'].value)==str(D)and ast.literal_eval(na['DRIVER'].value)==driver,'exact D11 and actual driver retarget')
def mask(raw,nodes):
 lines=raw.splitlines(keepends=True);ranges=[]
 for name in slots:
  n=nodes[name].value;a=sum(map(len,lines[:n.lineno-1]))+n.col_offset;b=sum(map(len,lines[:n.end_lineno-1]))+n.end_col_offset;ranges.append((a,b,('<'+name+'>').encode()))
 for a,b,v in sorted(ranges,reverse=True):raw=raw[:a]+v+raw[b:]
 return raw
ck(mask(old,oa)==mask(actual,na),'every byte outside D/DRIVER value spans conserved')
for nodes in (oa,na):
 for key in slots:nodes[key].value=ast.Constant(value='reviewed-'+key)
ck(ast.dump(ot,include_attributes=False)==ast.dump(nt,include_attributes=False),'all other binder AST conserved')
for oldnode in (n for n in ot.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))):
 newnode=[n for n in nt.body if getattr(n,'name',None)==oldnode.name][0]
 ck(ast.get_source_segment(old.decode(),oldnode)==ast.get_source_segment(actual.decode(),newnode),'unchanged binder component '+oldnode.name)
ck(ast.literal_eval(na['SESSIONS'].value)==[72360,87689,35992,None,46479,73700,64642,70628,20696,42707,46293,48634,87576],'all13 historical sessions including genuine NULL unchanged')
# Parse only finite literal metadata expressions; never import/execute the binder.
env={'R':str(R),'C':str(C),'E':str(E),'D':str(D)}
def literal(n):
 if isinstance(n,ast.Constant):return n.value
 if isinstance(n,ast.Name):return env[n.id]
 if isinstance(n,ast.BinOp)and isinstance(n.op,ast.Add):return literal(n.left)+literal(n.right)
 if isinstance(n,ast.Dict):return {literal(k):literal(v)for k,v in zip(n.keys,n.values)}
 raise AssertionError('unsupported finite literal')
fixed=literal(na['FIXED'].value);ck(len(fixed)==9 and fixed['decoder_receipt']==RECEIPT,'exact nine unchanged required FIXED metadata leaves')
oldpins=json.loads(metadata[ns['FIXED']['declaration']['path']])['input_refs']
for name,ref in fixed.items():
 read(ref);ck(oldpins.get(ref['path'])==ref['sha256'],'required metadata remains in retained old selection '+name)
required={v['path']:v['sha256']for v in fixed.values()};required[driver['path']]=driver['sha256']
ck(pins[driver['path']]==driver['sha256'],'retargeted driver actually authenticated in source chain')
ck(conservation['ordinary_history_13_unchanged']is True and conservation['capture_failure_not_added_as_ordinary_job']is True and all(conservation[k]is False for k in F),'history and no-authority conservation')
result={'schema':'promotion_v13_concrete_retry_binder_source_checks_v1','source_review_passed':True,'blocking_findings':[],'check_count':len(checks),'checks':checks,'offline_checked_source_metadata':dict(sorted(pins.items())),'required_input_pins':dict(sorted(required.items())),'actual_source':BINDER,'root_generation':GEN,'offline_generator_audit':OFF,'actual_binder_functions_executed':False,'source_only':True,**F}
cb=enc(result)
with(H/'checks.json').open('xb')as f:f.write(cb)
peer={'schema':'promotion_v13_concrete_retry_binder_independent_source_review_v1','issuer':'independent-source-review-agent','source_review_passed':True,'blocking_findings':[],'source':BINDER,'checked_files':{BINDER['path']:BINDER['sha256']},'checked_file_count':1,'required_input_pins':dict(sorted(required.items())),'required_fixed_metadata_count':9,'required_fixed_metadata_already_in_retained_old_selection':True,'offline_generator_audit':OFF,'offline_concrete_checks':{'path':str(H/'checks.json'),'sha256':sha(cb)},'actual_root_source_generation':GEN,'actual_placed_binder_reauthenticated':True,'only_D_DRIVER_values_changed':True,'all_other_source_bytes_and_functions_conserved':True,'ordinary_history_jobs':13,'source_observation_and_timestamp_remain_explicit_root_parameters':True,'actual_binding_or_history_or_capture_created':False,'physical_payload_identity_or_absence_observed':False,'source_only':True,'scope':'Concrete binder source clearance only. Required finite input pins are explicit; no arbitrary offline audit-map expansion is implied. Actual source-observation inputs, proposed binding timestamp and complete-history assertion remain separate root inputs. Binder functions were not invoked.',**F}
b=enc(peer)
with(H/'review.json').open('xb')as f:f.write(b)
print(json.dumps({'review':str(H/'review.json'),'sha256':sha(b),'bytes':len(b),'check_count':len(checks),'checked_file_count':1,'required_input_count':len(required),'checks_sha256':sha(cb),'source_only':True,**F},sort_keys=True))
