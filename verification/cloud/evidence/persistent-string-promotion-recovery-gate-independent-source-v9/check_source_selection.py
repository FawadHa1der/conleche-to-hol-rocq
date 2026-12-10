"""Independent source/AST conservation and exact selection checks for V9."""
import ast
import copy
import hashlib
import json
from pathlib import Path

R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v9';O=E/'persistent-string-promotion-recovery-gate-independent-source-v9'
checked={};cases=[]
def check(label,value):
    assert value,label;cases.append(label)
def read(p,d):
    p=Path(p);raw=p.read_bytes();check('pinned bytes '+str(p),hashlib.sha256(raw).hexdigest()==d);checked[str(p)]=d;return raw
def dump(node):return ast.dump(node,include_attributes=False)
def funcs(tree):return {n.name:n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
old_outer=read(E/'launch-persistent-string-promotion-actual-v8.py','8618c9df51015b1215d8d374a443c88be3937d981ea8123d6562c7b98ecffcc1')
new_outer=read(E/'launch-persistent-string-promotion-actual-v9.py','c56b5ef1ceab031936659f1c95c5d086150a3127f5d7303032e373a3fcfa9a6f')
old_guard=read(E/'run-persistent-string-promotion-guard-v8.py','616c17459a62591ea81744115d01c20561ad0ea1bc41264abf94a2236fd20c6b')
new_guard=read(E/'run-persistent-string-promotion-guard-v9.py','bd1b969ba85194df0a5438fa0d7ac7d62ada4ec83686f38e2dbb946b3b13823e')
helper=read(H/'observed_input_closure.py','912b12de6cd7595fb7b3c96dadee84cb2991206c6abceb1e3b986e59732ae9d9')
old_plan=json.loads(read(C/'persistent-string-promotion-launcher-candidate-v8.json','9bb68ebb603d93eaadebe1cb4c3ae7f4e996cbb89add10adff0863ee64e0645e'))
plan=json.loads(read(C/'persistent-string-promotion-launcher-candidate-v9.json','831a1f7c4a006b1d4154106467646d20b210e4f4c0cf235d60b64c6640296a4a'))
old_recovery=read(E/'persistent-string-promotion-recovery-gate-source-v8/recovery_operational_v8.py','bf174f0efc624744185db32f75a1abc375f6d8d6386eec45a5123e1ed75a4204')
new_recovery=read(H/'recovery_operational_v9.py','bf174f0efc624744185db32f75a1abc375f6d8d6386eec45a5123e1ed75a4204')
check('recovery validator entire bytes unchanged',old_recovery==new_recovery)
a,b=ast.parse(old_outer),ast.parse(new_outer);fa,fb=funcs(a),funcs(b);fh=funcs(ast.parse(helper))
check('only one new outer function',set(fb)-set(fa)=={'v9_validate_observed_input_closure'})
check('no prior outer function/class removed',set(fa)<=set(fb))
for name in fa:
    if name!='preflight_v7':check('unchanged outer definition '+name,dump(fa[name])==dump(fb[name]))
check('exact shared helper function AST in actual outer',dump(fb['v9_validate_observed_input_closure'])==dump(fh['v9_validate_observed_input_closure']))
for node in ast.parse(helper).body:
    if isinstance(node,ast.Assign):check('exact shared helper constant '+node.targets[0].id,sum(dump(n)==dump(node)for n in b.body)==1)
expected=copy.deepcopy(fa['preflight_v7'])
class Schema(ast.NodeTransformer):
    def visit_Constant(self,n):
        if n.value=='persistent_string_promotion_recovery_source_plan_v8':n.value='persistent_string_promotion_recovery_source_plan_v9'
        return n
expected=Schema().visit(expected);indices=[i for i,n in enumerate(expected.body)if isinstance(n,ast.For)and ast.unparse(n.iter)=='snapshot.files.items()'];check('one old closure loop',len(indices)==1)
expected.body[indices[0]]=ast.parse("v9_validate_observed_input_closure(snapshot, canonical, gate['input_refs'])").body[0]
check('actual preflight changes only schema and exact shared accounting call',dump(expected)==dump(fb['preflight_v7']))
body=fb['preflight_v7'].body
calls=[i for i,n in enumerate(body)if isinstance(n,ast.Expr)and isinstance(n.value,ast.Call)and isinstance(n.value.func,ast.Name)and n.value.func.id=='v9_validate_observed_input_closure']
check('shared helper called unconditionally once',len(calls)==1)
check('shared helper directly precedes unchanged full recovery validate',ast.unparse(body[calls[0]+1]).startswith("result = frame['modules']['recovery']['validate']("))
check('real canonical Python observation precedes predecessors and closure',next(i for i,n in enumerate(body)if ast.unparse(n)=="snapshot.file(python['resolved_path'], python['sha256'])")<next(i for i,n in enumerate(body)if ast.unparse(n)=='previous = predecessors(snapshot, plan)')<calls[0])
base_outer=read(plan['base_outer']['path'],plan['base_outer']['sha256']);base_guard=read(plan['base_guard']['path'],plan['base_guard']['sha256'])
for label,base,new in [('outer',base_outer,new_outer),('guard',base_guard,new_guard)]:
    bt=ast.parse(base);nt=ast.parse(new);check(label+' has expected terminal main footer',isinstance(bt.body[-1],ast.If))
    prefix=bt.body[:-1];check('complete V6 '+label+' prefix AST unchanged',[dump(n)for n in prefix]==[dump(n)for n in nt.body[:len(prefix)]])
changes={
'persistent-string-promotion-launcher-candidate-v8.json':'persistent-string-promotion-launcher-candidate-v9.json',
'9bb68ebb603d93eaadebe1cb4c3ae7f4e996cbb89add10adff0863ee64e0645e':'831a1f7c4a006b1d4154106467646d20b210e4f4c0cf235d60b64c6640296a4a',
'launch-persistent-string-promotion-actual-v8.py':'launch-persistent-string-promotion-actual-v9.py',
'8618c9df51015b1215d8d374a443c88be3937d981ea8123d6562c7b98ecffcc1':'c56b5ef1ceab031936659f1c95c5d086150a3127f5d7303032e373a3fcfa9a6f',
'persistent-string-promotion-recovery-root-source-review-v8.json':'persistent-string-promotion-recovery-root-source-review-v9.json',
'persistent-string-promotion-recovery-gate-source-v8/recovery_operational_v8.py':'persistent-string-promotion-recovery-gate-source-v9/recovery_operational_v9.py',
'persistent_string_promotion_recovery_root_source_review_v8':'persistent_string_promotion_recovery_root_source_review_v9',
'persistent_string_promotion_recovery_source_plan_v8':'persistent_string_promotion_recovery_source_plan_v9'}
expected_guard=old_guard.decode()
for old,new in changes.items():check('guard substitution exists '+old,old in expected_guard);expected_guard=expected_guard.replace(old,new)
check('entire guard bytes differ only by exact reviewed selection substitutions',expected_guard.encode()==new_guard)
expected_plan=copy.deepcopy(old_plan);expected_plan['schema']='persistent_string_promotion_recovery_source_plan_v9';expected_plan['source_root_review_path']=str(C/'persistent-string-promotion-recovery-root-source-review-v9.json');expected_plan['source_root_review_schema']='persistent_string_promotion_recovery_root_source_review_v9'
old_recovery_path=str(E/'persistent-string-promotion-recovery-gate-source-v8/recovery_operational_v8.py');new_recovery_path=str(H/'recovery_operational_v9.py')
expected_plan['modules']['recovery']['path']=new_recovery_path;sha=expected_plan['source_inputs'].pop(old_recovery_path);expected_plan['source_inputs'][new_recovery_path]=sha;expected_plan['source_inputs'][str(H/'observed_input_closure.py')]='912b12de6cd7595fb7b3c96dadee84cb2991206c6abceb1e3b986e59732ae9d9'
check('exact source-plan successor and no other field changes',expected_plan==plan)
for field in ('ready','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'):check('inert source plan '+field,plan[field]is False)
check('all18 actual anchors remain null',len(plan['actual_anchors'])==18 and all(v is None for v in plan['actual_anchors'].values()))
for key in ('base_plan','recipe','command_argv','concrete_recipe','destinations','resource_contract','source_modules','import_edges','expected_reuse','expected_fresh','expected_request_sha256'):check('unchanged admission/recipe field '+key,plan[key]==old_plan[key])
for p,d in plan['source_inputs'].items():read(p,d)
record={'schema':'persistent_string_promotion_v9_independent_source_selection_checks_v1','case_count':len(cases),'passed_count':len(cases),'cases':cases,'checked_files':dict(sorted(checked.items())),'actual_payloads_read':False,'actual_guard_outer_prepare_gate_or_scan_executed':False,'proof_acceptance':False,'full_port_complete':False}
raw=(json.dumps(record,sort_keys=True,indent=2,allow_nan=False)+'\n').encode();p=O/'source-selection-checks-v1.json'
with p.open('xb')as f:f.write(raw)
print(json.dumps({'path':str(p),'sha256':hashlib.sha256(raw).hexdigest(),'passed_count':len(cases),'checked_file_count':len(checked),'full_port_complete':False},sort_keys=True))
