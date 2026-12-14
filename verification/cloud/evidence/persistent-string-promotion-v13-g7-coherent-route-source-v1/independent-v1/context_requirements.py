"""Finite source-reader inspection for held route provenance; no reviewed code runs."""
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
 values=[n.value for n in ast.parse(raw).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id==name]
 assert len(values)==1;return values[0]
matpath=E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py'
mat=read(matpath,'5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71')
sources=ast.literal_eval(assignment(mat,'SOURCES'))
plan=json.loads(read(*sources['plan']))
readers={'MAT8':mat}
for role in ['guard','outer','helper','source_migration']:readers[role]=read(*sources[role])
additional={
 'provider09':(E/'persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/provider.draft09.py','b55630fa703309092b4cbbbf21e90287d89aca7ac570bfb652ac7fe0e5095ce3'),
 'planner':(E/'persistent-string-promotion-boundary-selection-v11-draft/assembler-source-v1/planner.draft04.py','0c95c3390961da7f48e3a834e537045e5857fa5d5e60218e5d4d471ba5cf7194'),
 'driver':(E/'persistent-string-promotion-boundary-selection-v11-draft/selection-resolution-source-v1/resolve.draft04.py','780033058be9a5faf693717368a776219128c70451ef03b721004fde85845c0d'),
 'capture':(E/'persistent-string-promotion-boundary-preparation-source-v10/prepare.py','78f0b3b4eb7cdfa012a45ffc15b0eb14be448e389ceaaf38d9f003f648748214'),
 'generic_downstream':(E/'persistent-string-promotion-v13-downstream-summary-integration-source-v1/build.py','3a25e4cc1e7e5e7d0b2bccbd93294dcf1ad28482dc5608a3bb44ccb4d942289f')}
for role,value in additional.items():readers[role]=read(*value)
heldroot=json.loads(read(C/'persistent-string-promotion-v13-g7-anchor-key-repair-root-source-review-v1.json','90fabf589cdeb5f728e1e65e56de567bd38590885d3a4278206901217cd1f5a8'))
context=plan['historical_representation']['source_clearance_context']
helper_slots=['helper','helper_freeze','helper_manifest','helper_peer'];provider_slots=['provider_freeze','provider_manifest','provider_peer']
check('existing provenance context has exactly four helper and three provider slots',set(context)==set(helper_slots+provider_slots))
check('existing context descriptors are explicit leaves',all(type(v)is dict and set(v)=={'path','sha256'}for v in context.values()))
check('all old context evidence remains explicit source input',all(plan['source_inputs'].get(v['path'])==v['sha256']for v in context.values()))
check('held repair review clears only ce4 source bytes',heldroot['source_review_passed']is True and heldroot['held_candidate']['sha256']=='ce4f8d19603a8aebec602285b1224641dd70be29910693455839c80b878005bd'and heldroot['combined_runtime_source_clearance_reissued']is heldroot['dependent_source_pins_retargeted']is heldroot['runtime_admission']is False)
keys=['source_clearance_context','helper_manifest','helper_freeze','helper_peer']
literal_survey={}
for role,raw in readers.items():
 values=[n.value for n in ast.walk(ast.parse(raw))if isinstance(n,ast.Constant)and type(n.value)is str]
 matches={key:sum(key in value for value in values)for key in keys}
 literal_survey[role]=matches
 check('no direct context/helper-evidence key consumer in '+role,all(count==0 for count in matches.values()))
check('old plan schema and review schema are semantic V13',plan['schema']=='persistent_string_promotion_recovery_source_plan_v13'and plan['source_root_review_schema']=='persistent_string_promotion_recovery_root_source_review_v13')
check('18 actual anchors remain null and source flags false',len(plan['actual_anchors'])==18 and all(v is None for v in plan['actual_anchors'].values())and all(plan[k]is False for k in ['ready','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete']))
check('original source_inputs finite892',len(plan['source_inputs'])==892)
check('current plan source_inputs excludes current plan/dispatch/review hash cycles',all(sources[k][0]not in plan['source_inputs']for k in ['plan','guard','outer','source_root','source_peer']))
guard_modules=ast.literal_eval(assignment(readers['guard'],'V7_MODULES'))
check('active module identity is current plan/guard equality',guard_modules==plan['modules'])
check('guard enforces module equality before loading',"same_json(plan['modules'],V7_MODULES)"in readers['guard'].decode()and "buffers={name:probe.bind(value['path'],value['sha256'])for name,value in V7_MODULES.items()}"in readers['guard'].decode())
check('guard/MAT enforce explicit input map hashes',"probe.map(plan['source_inputs'])"in readers['guard'].decode()and "memory.map(plan['source_inputs'])"in mat.decode())
check('outer enforces plan source map and receives helper from frame',"for path,digest in v7plan['source_inputs'].items():snapshot.file(path,digest)"in readers['outer'].decode()and "frame['modules']['recovery']['validate']"in readers['outer'].decode())
check('source migration has no current helper descriptor pin',sources['helper'][0].encode()not in readers['source_migration']and sources['helper'][1].encode()not in readers['source_migration'])
anchors={}
for role,names in {'MAT8':['source_closure','prepare','materialize'],'guard':['v7_source_authority','main_v7'],'outer':['preflight_v7'],'helper':['validate','new_representation_provider']}.items():
 tree=ast.parse(readers[role]);anchors[role]={}
 for name in names:
  node=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name==name);anchors[role][name]={'first_line':node.lineno,'last_line':node.end_lineno}
result={
 'schema':'promotion_v13_g7_coherent_route_context_requirements_v1','source_inspection_passed':True,'checks':checks,'check_count':len(checks),'checked_files':dict(sorted(checked.items())),'reader_literal_survey':literal_survey,'source_function_anchors':anchors,
 'runtime_contract':'The inspected active readers enforce module identity, explicit source_inputs hashes and combined source/gate identities. They do not directly interpret historical_representation.source_clearance_context or recursively select its descriptor leaves. This is a finite reader trace, not a universal whole-program proof.',
 'plan_fields_to_change':['modules.recovery: fresh helper V14 path with exact ce4 digest','source_inputs: retain all892 original pairs and add only an explicitly declared finite set of fresh helper/repair provenance leaves','source_root_review_path: chosen fresh combined root path, no future hash','historical_representation.source_clearance_context.helper: fresh active helper descriptor','historical_representation.source_clearance_context.helper_manifest: actual repair manifest descriptor','historical_representation.source_clearance_context.helper_freeze: actual repair freeze descriptor','historical_representation.source_clearance_context.helper_peer: actual final independent repair review descriptor'],
 'plan_fields_to_retain':['schema and source_root_review_schema remain V13','all18 null actual anchors and every false authorization/acceptance/readiness flag','base/current recipe, command, destinations, counts, import edges, historical provenance/migrations and resource contract','historical_representation provider/verification/policy descriptors, limits, logical obligations and flags','all three provider source_clearance_context descriptors','all other module descriptors and every old source_inputs pin, including displaced helper evidence'],
 'old_context':context,'helper_slots_retargeted':helper_slots,'provider_slots_unchanged':provider_slots,
 'held_root_limit':'The supplied root90fab clearance authenticates the held candidate only. The builder may copy exact ce4 bytes to a held future-helper buffer and describe provenance; it cannot claim future canonical placement or combined runtime clearance has already occurred.',
 'source_input_rules':['Every original892 path/hash pair is retained exactly; conflicting aliases reject.','A provenance descriptor does not select itself merely by occurring in source_clearance_context. Explicitly enumerate required new leaves.','Do not recursively expand every nested repair/root checked map or substitute a manifest for a required direct leaf.','No hash of the new plan itself, new outer, new guard, or current combined root/peer belongs in new plan.source_inputs. Those downstream reviewers/dispatchers depend on the plan hash.','Historical prior plan/guard/outer/review leaves may be retained as finite ancestry under their old paths/hashes; they are not current authority.'],
 'four_output_conservation':{'helper':'Exact ce4 candidate bytes, no edits or operational execution.','plan':'Only the listed active fields and finite additive source_inputs change; no future clearance issued.','outer':'Only V7_PLAN and V7_PLAN_SHA assignment values change; all other AST/function bytes, closure predicates, migration code and policies conserved.','guard':'Only V7_PLAN, V7_PLAN_SHA, V7_OUTER, V7_OUTER_SHA, V7_REVIEW and V7_MODULES.recovery change; all other code and predicates conserved.'},
 'ordered_edges':['held helper/repair evidence -> plan','plan -> outer','plan + outer + helper + chosen review path -> guard','placed four-output identities + independent review -> future combined root','future combined root/peer + four-output identities -> future MAT successor'],
 'source_generation_performed':False,'reviewed_code_executed':False,'future_canonical_or_combined_clearance_issued':False,'actual_target_writes':False,'runtime_admission':False,'proof_credit':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
b=(json.dumps(result,sort_keys=True,indent=2)+'\n').encode()
with(O/'context-requirements.json').open('xb')as f:f.write(b)
print(json.dumps({'report_sha256':hashlib.sha256(b).hexdigest(),'checks':len(checks),'metadata_pins':len(checked),'reviewed_code_executed':False,'full_port_complete':False},sort_keys=True))
