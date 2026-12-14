"""Finite source dependency trace only; no imports of reviewed code or execution."""
import ast,hashlib,json
from pathlib import Path
O=Path(__file__).parent;C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');E=C/'evidence'
checked={};checks=[]
def read(p,h):
 with Path(p).open('rb')as f:b=f.read(16*2**20+1)
 assert len(b)<=16*2**20 and hashlib.sha256(b).hexdigest()==h
 checked[str(p)]=h;return b
def check(label,v):
 assert v,label
 checks.append(label)
def assignment(raw,name):
 rows=[n.value for n in ast.parse(raw).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id==name]
 assert len(rows)==1;return rows[0]
def fn(raw,name):
 rows=[n for n in ast.parse(raw).body if isinstance(n,ast.FunctionDef)and n.name==name];assert len(rows)==1
 n=rows[0];return ast.get_source_segment(raw.decode(),n),{'first_line':n.lineno,'last_line':n.end_lineno}
matpath=E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py'
mat=read(matpath,'5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71')
sources=ast.literal_eval(assignment(mat,'SOURCES'))
raws={role:read(*sources[role])for role in ['plan','guard','outer','helper','source_root','source_peer','source_migration']}
plan=json.loads(raws['plan']);root=json.loads(raws['source_root']);peer=json.loads(raws['source_peer'])
anchor_functions={'mat':['modules','retained_pure_functions','source_closure','prepare','materialize'],'guard':['v7_source_authority','v7_bind_base_source_closure','main_v7'],'outer':['v7_checked_frame','preflight_v7'],'helper':['source_reviews','validate']}
texts={};anchors={}
for role,names in anchor_functions.items():
 raw=mat if role=='mat'else raws[role];texts[role]={};anchors[role]={}
 for name in names:texts[role][name],anchors[role][name]=fn(raw,name)
helperref={'path':sources['helper'][0],'sha256':sources['helper'][1]}
check('current MAT/plan/guard agree on old helper',plan['modules']['recovery']==helperref and ast.literal_eval(assignment(raws['guard'],'V7_MODULES'))['recovery']==helperref)
check('old helper remains selected source obligation',plan['source_inputs'][helperref['path']]==helperref['sha256']and root['checked_files'][helperref['path']]==helperref['sha256'])
check('current root exact peer join',root['independent_source_review']=={'path':sources['source_peer'][0],'sha256':sources['source_peer'][1]})
check('current finite plan/root/peer map sizes',len(plan['source_inputs'])==892 and len(root['checked_files'])==1278 and len(peer['checked_files'])==1276)
check('current plan excludes self/current dispatch/review cycle pins',all(sources[k][0]not in plan['source_inputs']for k in ['plan','guard','outer','source_root','source_peer']))
check('MAT module load is direct SOURCES helper',"for name in ('post','peer','capture','helper'):"in texts['mat']['modules']and "result['recovery' if name=='helper' else name]=scope"in texts['mat']['modules'])
check('prepare uses loaded helper directly',"checked=modules(memory);h=checked['recovery']"in texts['mat']['prepare']and "leaders,pids,last,sessions=h['later_history']"in texts['mat']['prepare'])
check('prepare lacks module equality predicate',"plan['modules']"not in texts['mat']['prepare']and "plan['modules']"not in texts['mat']['source_closure'])
check('MAT combined source map is required subset not exact equality',"all(root['checked_files'].get(p)==h for p,h in required.items())"in texts['mat']['source_closure'])
check('MAT source closure retains old plan source obligations',"memory.map(root['checked_files']);memory.map(plan['source_inputs'])"in texts['mat']['source_closure'])
check('MAT preparation uses base closure only from guard',"guard_names={'require','strict_json','same_json','v7_bind_base_source_closure'}"in texts['mat']['retained_pure_functions']and "guard['v7_bind_base_source_closure']"in texts['mat']['source_closure'])
check('outer closure and migration fragments must remain byte-AST identical',"'shared outer closure differs from reviewed standalone source'"in texts['mat']['retained_pure_functions']and "'exact V13 embedded migration source differs'"in texts['mat']['retained_pure_functions'])
check('materialization emits MAT-selected active dispatch descriptors',"'plan':ref('plan'),'base_plan':plan['base_plan'],'guard':ref('guard'),'launcher':ref('outer')"in texts['mat']['materialize']and "'source_root_review':ref('source_root'),'source_peer_review':ref('source_peer')"in texts['mat']['materialize'])
check('guard requires fixed active plan and outer identities',"same_json(gate['plan'],{'path':str(V7_PLAN),'sha256':V7_PLAN_SHA})"in texts['guard']['v7_source_authority']and "same_json(gate['launcher'],{'path':str(V7_OUTER),'sha256':V7_OUTER_SHA})"in texts['guard']['v7_source_authority'])
check('guard requires fixed active root-review path',"gate['source_root_review'].get('path')==str(V7_REVIEW)"in texts['guard']['v7_source_authority'])
check('guard requires exact active plan module map',"same_json(plan['modules'],V7_MODULES)"in texts['guard']['main_v7'])
check('guard binds and executes its exact module map',"buffers={name:probe.bind(value['path'],value['sha256'])for name,value in V7_MODULES.items()}"in texts['guard']['main_v7']and "for name,content in buffers.items():"in texts['guard']['main_v7'])
check('outer independently authenticates V7 plan and calls handed helper',"v7plan=snapshot.json(V7_PLAN,V7_PLAN_SHA)"in texts['outer']['preflight_v7']and "frame['modules']['recovery']['validate']"in texts['outer']['preflight_v7'])
check('helper validates complete history again in materializer and guard phases',"representation_phase='guard.validate'"in texts['helper']['validate']and "representation_phase='materializer.validate'"in texts['helper']['validate']and 'leaders,pids,last,sessions=later_history'in texts['helper']['validate'])
check('source migration does not pin current operational helper',helperref['path'].encode()not in raws['source_migration']and helperref['sha256'].encode()not in raws['source_migration'])
check('active helper clearance context currently records old represented source',plan['historical_representation']['source_clearance_context']['helper']['sha256']==helperref['sha256'])
edges=[
 {'from':'fresh repaired helper and its source evidence','to':'new plan','contract':'modules.recovery selects the fresh helper; source_inputs adds exact new leaves and retains required old obligations; active helper clearance context points to actual new repair reviews, not old af2fa approval'},
 {'from':'new plan','to':'new outer','contract':'V7_PLAN path and SHA; all migration/observed-input closure predicates and resource checks preserved'},
 {'from':'new plan, new outer, fresh repaired helper, chosen fresh combined-root path','to':'new guard','contract':'V7_PLAN/V7_PLAN_SHA, V7_OUTER/V7_OUTER_SHA, V7_REVIEW path, V7_MODULES.recovery; no root review digest embedded'},
 {'from':'new helper/plan/outer/guard and retained source closure','to':'new combined peer, then new combined root','contract':'exact current source clearance; root binds peer descriptor and full required map; do not create a cycle by pinning the future MAT that embeds this root digest'},
 {'from':'new helper/plan/outer/guard/combined root/peer','to':'MAT successor','contract':'SOURCES pins coherent active tuple; retain source_closure/prepare/materialize/helper-validation predicates; source_migration and historical proofs stay unchanged'},
 {'from':'MAT successor and its reviews','to':'fresh selection/binding/capture/control records','contract':'fresh paths, exact pins and explicit bounded closure/budgets required; old source and failed runs remain immutable; this note does not generate or admit them'}]
result={'schema':'promotion_v13_g7_repair_finite_dependency_note_v1','source_dependency_analysis_passed':True,'checks':checks,'check_count':len(checks),'checked_files':dict(sorted(checked.items())),'source_function_anchors':anchors,'preparation_only_assessment':'At the inspected source-contract level a MAT successor can load the repaired helper and fresh combined root/peer while retaining old plan/guard/outer, because prepare does not compare plan.modules with the loaded helper and source_closure accepts extra checked pins. This is not a runtime-success or final-route claim.','end_to_end_assessment':'Old guard fixes the old combined-root path, enforces old plan.modules/V7_MODULES equality and executes the old helper; old outer fixes the old plan and invokes the guard-provided helper. Therefore a mixed preparation context is not a coherent repaired final route. Finish the finite active dependency tuple before production preparation intended for end-to-end use.','finite_ordered_graph':edges,'preserve':['all historical helper/plan/guard/outer/review artifacts as required ancestry','v13 source_migration and exact embedded migrations unless an independently discovered need changes scope','provider policy, map tags, complete historical maps, archive verification and resource limits','generic downstream parameterized builder and collector7 according to separate parent trace; not re-audited by this note'],'active_clearance_context_requirement':'The successor plan must cite actual new repair candidate/review/manifest/freeze for the active helper, and preserve old source_clearance_context artifacts as historical ancestry. No global replacement or reuse of old approval for changed bytes.','not_a_recursive_final_audit':True,'generated_sources_or_parameters':False,'any_reviewed_source_executed':False,'actual_target_writes':False,'runtime_admission':False,'proof_credit':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
b=(json.dumps(result,sort_keys=True,indent=2)+'\n').encode()
with(O/'dependency-note.json').open('xb')as f:f.write(b)
print(json.dumps({'note_sha256':hashlib.sha256(b).hexdigest(),'checks':len(checks),'metadata_pins':len(checked),'source_dependency_analysis_passed':True,'full_port_complete':False},sort_keys=True))
