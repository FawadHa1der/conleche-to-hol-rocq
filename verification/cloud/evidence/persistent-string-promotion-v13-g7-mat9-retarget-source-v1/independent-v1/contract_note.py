"""Finite MAT9 retarget contract inspection; no operational code execution."""
import ast
import hashlib
import json
from pathlib import Path
I=Path(__file__).parent
E=I.parent.parent
C=E.parent
Q=E/'persistent-string-promotion-v13-g7-coherent-route-source-v2'
A=E/'persistent-string-promotion-v13-g7-coherent-route-root-v1'
pins={};checks=[]
def read(p,h):
    with Path(p).open('rb')as f:b=f.read(16*2**20+1)
    assert len(b)<=16*2**20 and hashlib.sha256(b).hexdigest()==h
    pins[str(p)]=h;return b
def yes(label,v):
    assert v,label
    checks.append(label)
def assign(raw,name):
    return next(n.value for n in ast.parse(raw).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id==name)
def function(tree,name):return next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name==name)
mat_path=E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py'
mat=read(mat_path,'5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71')
tree=ast.parse(mat);sources=ast.literal_eval(assign(mat,'SOURCES'))
generation=json.loads(read(A/'generation.json','b9db2f3829c68602b3b97d4b02b131392dadbaadedbeb57ca334917fa1316a98'))
builder_root_path=C/'persistent-string-promotion-v13-g7-coherent-route-builder-root-source-review-v1.json'
builder_root=json.loads(read(builder_root_path,'f8af40445fcffc6d04e186ffc353845fe763e67b6beeeaf09f6e7ab25680188d'))
peer_path=Q/'concrete-independent-v1/review.json'
placement_peer=json.loads(read(peer_path,'9ced6f60f200f3cca5d1087e20486f1c7f05235c80adc2054a0d8cede8206a5e'))
actual=placement_peer['actual_source_outputs_read']
buffers={k:read(v['path'],v['sha256'])for k,v in actual.items()}
yes('actual placement peer binds exactly four concrete source pins',placement_peer['source_placement_review_passed']is True and placement_peer['checked_files']=={v['path']:v['sha256']for v in actual.values()}and len(actual)==4)
yes('actual generation and concrete peer agree on all four source descriptors',generation['actual_outputs']=={v['path']:v for v in actual.values()}and generation['builder_root_source_review']=={'path':str(builder_root_path),'sha256':pins[str(builder_root_path)]})
yes('generation root and peer grant no combined or runtime authority',all(d['combined_source_sufficiency_passed']is False and d['runtime_admission']is False and d['full_port_complete']is False for d in[generation,builder_root,placement_peer]))
yes('old materializer27 roles and62250 bytes fixed',len(sources)==27 and len(mat)==62250)
changed=['helper','plan','outer','guard','source_root','source_peer']
for k in changed:
    yes('unique path and hash occurrence in source role '+k,mat.count(sources[k][0].encode())==mat.count(sources[k][1].encode())==1)
source_closure=function(tree,'source_closure')
exact_calls=[n for n in ast.walk(source_closure)if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='exact']
fields=exact_calls[0].args[1].value.split()
root_fields=['schema','issuer','recorded_utc','source_review_passed','blocking_findings','checked_files','independent_source_review','execution_authorization','proof_acceptance','full_port_complete']
yes('root exact semantic schema has ten fields',len(exact_calls)==1 and fields==root_fields)
closure_text=ast.get_source_segment(mat.decode(),source_closure)
yes('root schema stays V13 and joins exact current peer descriptor',"root['schema']=='persistent_string_promotion_recovery_root_source_review_v13'"in closure_text and "root['independent_source_review']==ref('source_peer')"in closure_text)
yes('current MAT has no closed peer schema predicate',"peer['schema']"not in closure_text and "false(peer)"in closure_text)
yes('combined source maps require component subset and read all root extras',"root['checked_files'].get(p)==h for p,h in required.items()"in closure_text and "memory.map(root['checked_files'])"in closure_text)
prepare=function(tree,'prepare');first=prepare.body[0]
yes('prepare validates both review descriptors before Memory construction',isinstance(first,ast.For)and ast.literal_eval(first.iter)==('source_root','source_peer')and "descriptor(ref(key))"in ast.get_source_segment(mat.decode(),first)and next(n.lineno for n in ast.walk(prepare)if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='Memory')>first.end_lineno)
module_text=ast.get_source_segment(mat.decode(),function(tree,'modules'))
yes('helper module loading uses the retargeted helper descriptor',"for name in ('post','peer','capture','helper')"in module_text and "value=ref(name)"in module_text and "result['recovery' if name=='helper' else name]=scope"in module_text)
retained_text=ast.get_source_segment(mat.decode(),function(tree,'retained_pure_functions'))
yes('guard outer and migration reads use descriptors rather than old hardcoded paths',all(x in retained_text for x in["memory.raw(ref('guard'))","memory.raw(ref('outer'))","memory.raw(ref('source_migration'))","('outer',legacy),('guard',guard)"]))
materialize_text=ast.get_source_segment(mat.decode(),function(tree,'materialize'))
yes('gate source refs continue to come from retargeted descriptors',all(x in materialize_text for x in["'plan':ref('plan')","'guard':ref('guard')","'launcher':ref('outer')","'source_root_review':ref('source_root')","'source_peer_review':ref('source_peer')"]))
dest=ast.get_source_segment(mat.decode(),assign(mat,'OUTPUT'));history=ast.get_source_segment(mat.decode(),assign(mat,'HISTORY_PATH'));gate=ast.get_source_segment(mat.decode(),assign(mat,'GATE_PATH'))
yes('fixed destination remains boundary bindingsV10 with existing history/gate basenames',dest=="E+'/persistent-string-promotion-boundary-bindings-v10'"and history=="OUTPUT+'/post-disposition-history.json'"and gate=="OUTPUT+'/root-one-shot-gate.json'")
plan=json.loads(buffers['plan']);guard_modules=ast.literal_eval(assign(buffers['guard'],'V7_MODULES'))
yes('placed plan and guard module identities agree on actual helper',plan['modules']==guard_modules and plan['modules']['recovery']=={k:actual['helper'][k]for k in['path','sha256']})
yes('placed plan remains semanticV13 with all18 null anchors',plan['schema']=='persistent_string_promotion_recovery_source_plan_v13'and len(plan['actual_anchors'])==18 and all(v is None for v in plan['actual_anchors'].values()))
with Path(__file__).open('rb')as f:b=f.read(16*2**20+1)
assert len(b)<=16*2**20
pins[str(Path(__file__))]=hashlib.sha256(b).hexdigest()
report={'schema':'promotion_v13_g7_mat9_retarget_contract_inspection_v1','source_contract_inspection_passed':True,'checks':checks,'check_count':len(checks),'checked_files':{str(mat_path):pins[str(mat_path)]},'offline_audit_checked_files':dict(sorted({p:h for p,h in pins.items()if p!=str(mat_path)}.items())),
'retarget_roles':changed,'unchanged_source_role_count':21,'source_bytes_before':62250,'actual_four_source_descriptors':actual,
'root_closed_fields':root_fields,'root_semantic_schema':'persistent_string_promotion_recovery_root_source_review_v13',
'future_root_path':str(C/'persistent-string-promotion-recovery-root-source-review-v14.json'),'future_peer_path':str(C/'persistent-string-promotion-recovery-independent-source-review-v14.json'),
'future_root_sha256':None,'future_peer_sha256':None,'future_peer_closed_schema':'pending explicit contract from combined-source reviewer',
'pending_gate':'The two unresolved review descriptors must remain null and prepare must reject them before constructing Memory. Do not execute prepare to demonstrate this; source position and descriptor guards suffice.',
'staged_resolver_requirements':['Exact authenticated buffers and descriptors for both actual future review documents; no fabricated root clearance.','Exact ten root fields and semanticV13 schema; issuer root, source_review_passed true, blocking_findings empty, all three authority flags false.','Exact root.independent_source_review path/hash join to supplied actual peer; validate the independently specified current peer schema and source-only fields.','Authenticate four canonical source descriptors against actual generation and concrete peer; preserve all21 other SOURCES entries.','Join actual plan/guard/outer/helper and direct support reader requirements to the reviewed complete combined-source map.901 is only the direct component, never the full source authority.','Reject current MAT9/source-root self cycles; preserve historical ancestors separately.','Only six SOURCES descriptor values may change; all remaining bytes, functions/classes, destination/history/gate, source migration, buffer limits and predicates remain exact.'],
'operational_code_executed':False,'actual_target_writes':False,'future_combined_clearance_issued':False,'combined_source_sufficiency_passed':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
raw=(json.dumps(report,sort_keys=True,indent=2)+'\n').encode()
with(I/'contract-note.json').open('xb')as f:f.write(raw)
print(json.dumps({'contract_note_sha256':hashlib.sha256(raw).hexdigest(),'checks':len(checks),'metadata_pins':len(pins),'future_root_sha256':None,'future_peer_sha256':None,'full_port_complete':False},sort_keys=True))
