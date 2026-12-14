"""Review actual placed driver source; never invoke its resolver or census."""
import ast,builtins,hashlib,io,json,os
from pathlib import Path
from unittest.mock import patch
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';D=E/'persistent-string-promotion-boundary-selection-v11-draft'
H=D/'selection-resolution-independent-v1';O=E/'persistent-string-promotion-v13-next-selection-driver-independent-v1';G=E/'persistent-string-promotion-v13-next-selection-root-driver-v1'
F={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
DRIVER={'path':str(D/'selection-resolution-source-v1/resolve.draft04.py'),'sha256':'780033058be9a5faf693717368a776219128c70451ef03b721004fde85845c0d'}
GEN={'path':str(G/'source-generation.json'),'sha256':'a7029fe980ff3ce6e89d848b14ceb72e3ff38748c440d2eb681cfef12e5aa31e'}
OFF={'path':str(O/'manifest.json'),'sha256':'95ccebd57f3ea268f6e3cb9da9245d25e61589276bdcc48f9269825a8ea4d576'}
pins={};checks=[]
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(v):return (json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def ck(v,s):
 if not v:raise AssertionError(s)
 checks.append(s)
def read(ref):
 p,h=ref['path'],ref['sha256'];ck(p.startswith(str(C)+'/'),'source metadata domain '+p);b=Path(p).read_bytes();ck(sha(b)==h,'source metadata hash '+p);ck(p not in pins or pins[p]==h,'source metadata consistency '+p);pins[p]=h;return b
def deny(*a,**k):raise AssertionError('pure source derivation called external observation')
offline=json.loads(read(OFF));review=json.loads(read({'path':str(O/'review.json'),'sha256':'499f63ada88dfb28c134c5d1a83c6b7d70a71c9102faf7a8444b5e1a50208472'}))
ck(offline['source_review_passed']is True and offline['blocking_findings']==[] and offline['concrete_driver_clearance_issued']is False,'offline generator review has no prior concrete driver authority')
ck(review['check_count']==405 and review['semantic_rejection_count']==46 and review['all_driver_function_bytes_conserved']is True,'completed generator parameter/delta review is bound')
generation=json.loads(read(GEN));ck(generation['actual_placement_completed']is True and generation['actual_driver_or_stat_executed']is False and generation['concrete_driver_clearance_issued']is False,'root placed driver without invoking resolver/stat')
ck(generation['actual_placed_source']==DRIVER,'exact actual root driver placement pin')
root_ref=generation['root_transform_source_clearance'];ck(root_ref=={'path':str(C/'persistent-string-promotion-v13-retry-driver-transform-root-source-review-v1.json'),'sha256':'3c6a1a15e8c11ba5a7946201d09623a007427ab3a837b36fdc58551d7b8df169'},'exact root generic transform clearance')
root=json.loads(read(root_ref));ck(root['issuer']=='root'and root['source_review_passed']is True and root['blocking_findings']==[] and all(root[k]is False for k in F),'root transform clearance remains source-only')
params=json.loads(read(generation['parameters']));ck(params==review['actual_parameters']==generation['conservation']['parameters'],'exact actual planner root/peer parameters across reviews and placement')
source=read(review['source']);ck(review['source']==offline['source'] and review['source']['sha256']=='aa4cd4168912fed092d74d610d6ede943490f9fbebd482fda865981a2d040eaf','same reviewed standalone generator source')
ns={'__name__':'concrete_driver_review_pure_generator'};exec(compile(source,review['source']['path'],'exec'),ns)
expected_paths={ns['FIXED'][k]['path']for k in ('plan','final_plan','configuration','declaration','template','proposal','freeze','planner','driver')}|{ns['TARGETS'][k]for k in ('proposal','template','planner')}|{params[k]['path']for k in ('planner_root','planner_peer')}
declared=generation['conservation']['checked_source_metadata'];ck(set(declared)==expected_paths,'finite exact fourteen generator inputs only')
metadata={p:read({'path':p,'sha256':h})for p,h in declared.items()}
with patch.object(builtins,'open',deny),patch.object(io,'open',deny),patch.object(os,'stat',deny),patch.object(os,'lstat',deny),patch.object(os,'system',deny),patch.object(os,'fork',deny):held,conservation=ns['build_driver'](params,metadata)
actual=read(DRIVER);ck(len(actual)==15420,'actual driver exact 15420 bytes');ck(held=={DRIVER['path']:actual},'actual driver equals pure rederived held buffer');ck(conservation==generation['conservation'],'exact conservation record agrees with root placement')
ck(review['held_driver']=={**DRIVER,'bytes':15420},'actual placed driver equals independently reviewed held buffer')
old=metadata[ns['FIXED']['driver']['path']];ot,nt=ast.parse(old),ast.parse(actual)
def assignments(tree):return {n.targets[0].id:n for n in tree.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
oa,na=assignments(ot),assignments(nt);slots={'D','TEMPLATE','FIXED'}
def mask(raw,nodes):
 lines=raw.splitlines(keepends=True);ranges=[]
 for name in slots:
  n=nodes[name].value;a=sum(map(len,lines[:n.lineno-1]))+n.col_offset;b=sum(map(len,lines[:n.end_lineno-1]))+n.end_col_offset;ranges.append((a,b,('<'+name+'>').encode()))
 for a,b,v in sorted(ranges,reverse=True):raw=raw[:a]+v+raw[b:]
 return raw
ck(mask(old,oa)==mask(actual,na),'every actual driver byte outside exact three value slots conserved')
for nodes in (oa,na):
 for key in slots:nodes[key].value=ast.Constant(value='reviewed-'+key)
ck(ast.dump(ot,include_attributes=False)==ast.dump(nt,include_attributes=False),'all other actual driver AST conserved')
for name in ('resolve','validate_role','census','output_path','main','Metadata'):
 oldnode=[n for n in ot.body if getattr(n,'name',None)==name][0];newnode=[n for n in nt.body if getattr(n,'name',None)==name][0]
 ck(ast.get_source_segment(old.decode(),oldnode)==ast.get_source_segment(actual.decode(),newnode),'unchanged actual driver component '+name)
ck(all(conservation[k]is False for k in F) and conservation['role_contract_remains_explicit_late_CLI_descriptor']is True,'separate root role and operational admission remain required')
check_report={'schema':'promotion_v13_concrete_retry_driver_source_checks_v1','source_review_passed':True,'blocking_findings':[],'check_count':len(checks),'checks':checks,'offline_checked_source_metadata':dict(sorted(pins.items())),'actual_source':DRIVER,'root_generation':GEN,'offline_generator_audit':OFF,'actual_driver_resolver_stat_or_consumer_executed':False,'source_only':True,**F}
cb=enc(check_report)
with(H/'checks.json').open('xb')as f:f.write(cb)
peer={'schema':'promotion_v13_concrete_retry_driver_independent_source_review_v1','issuer':'independent-source-review-agent','source_review_passed':True,'blocking_findings':[],'source':DRIVER,'checked_files':{DRIVER['path']:DRIVER['sha256']},'checked_file_count':1,'offline_generator_audit':OFF,'offline_concrete_checks':{'path':str(H/'checks.json'),'sha256':sha(cb)},'actual_root_source_generation':GEN,'actual_placed_driver_reauthenticated':True,'only_D_TEMPLATE_FIXED_values_changed':True,'all_other_driver_source_bytes_conserved':True,'role_contract_remains_explicit_later_input':True,'actual_driver_or_stat_executed':False,'physical_payload_identity_or_absence_observed':False,'actual_selection_or_binding_issued':False,'source_only':True,'scope':'Concrete driver source clearance only. Its source/stat algorithm is unchanged and was not invoked. Offline audit references do not expand checked_files; actual source/stat execution and final phase admission remain separate.',**F}
b=enc(peer)
with(H/'review.json').open('xb')as f:f.write(b)
print(json.dumps({'review':str(H/'review.json'),'sha256':sha(b),'bytes':len(b),'check_count':len(checks),'checked_file_count':1,'checks_sha256':sha(cb),'source_only':True,**F},sort_keys=True))
