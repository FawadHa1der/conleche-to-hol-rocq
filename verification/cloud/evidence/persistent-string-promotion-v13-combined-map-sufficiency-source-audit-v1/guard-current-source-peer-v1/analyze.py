"""Source-only guard/current694/original583 obligation audit; no consumer import."""
import ast,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';HERE=Path(__file__).parent
H=E/'persistent-string-promotion-v13-g7-coherent-route-source-v2';checks=[];observed={}
def sha(b):return hashlib.sha256(b).hexdigest()
def check(v,label):
 if not v:raise AssertionError(label)
 checks.append(label)
def read(p,h):
 b=p.read_bytes();check(sha(b)==h,'exact source/metadata pin '+str(p));observed[str(p)]={'sha256':h,'bytes':len(b)};return b
def doc(p,h):return json.loads(read(p,h))
oldroot=doc(C/'persistent-string-promotion-recovery-root-source-review-v13.json','19a88b4ded215981b4eee45bab3c9187152f3fd0599ea607ccb02b261fd0552c')
oldpeer=doc(C/'persistent-string-promotion-recovery-independent-source-review-v13.json','6ab1a790d8219fcca4ccd64e9f76ee81f61186f8b50266230a8ba7753fe35968')
component=doc(E/'persistent-string-promotion-v13-g7-coherent-route-phase-analysis-v1/component-union-v1.json','b33c75e21e6c159ce75bb99984ea0cb4d7ec74e02e308a7c795646879d20d058')
plan=doc(H/'held/plan-v14.json','8365799324f6517e3495a0dd5edd6cea7bbd27a7ba22c31b77daf5fe976751f6')
regression=doc(H/'regression.json','0159663538df097e8fec02bea4199053cb2fa0bcbd69447d19d70bb001a14456')
recipe=doc(Path(plan['current_recipe']['path']),plan['current_recipe']['sha256']);deps=doc(Path(recipe['plan']['path']),recipe['plan']['sha256'])
base=doc(Path(plan['base_plan']['path']),plan['base_plan']['sha256']);base_root=doc(Path(base['root_recipe_review']['path']),base['root_recipe_review']['sha256'])
oldguard=read(E/'run-persistent-string-promotion-guard-v13.py','582b357bbee221320917326624de9dd4eefdd2319884935e653c819343e589f1')
oldouter=read(E/'launch-persistent-string-promotion-actual-v13.py','ae8e2d2d2c0b3c24b97c331fddda7179f664b712fc6a6111a2d39663a5d0f330')
guard=read(H/'held/guard-v14.py','d9288a54217e0493e74eff9fb9ee9c27ec4c5fa0d141c1913ac8476afaf8e68e')
outer=read(H/'held/outer-v14.py','b61b1c16a8798b08b13b4a09b18a9213125b347bc7e9124016c651045303483f')
migration=read(E/'persistent-string-promotion-recovery-gate-source-v13/source_migration.py','b62997ab33ec7ed605cad3a560cb333ec1b6e4e6e6c0c6688e4acdcbfd46f3ed')
producer=read(Path(recipe['producer']['path']),recipe['producer']['sha256'])
def fns(b):return {n.name:n for n in ast.parse(b).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def seg(b,n):return ast.get_source_segment(b.decode(),n)
gd=fns(guard);og=fns(oldguard);od=fns(outer);oo=fns(oldouter);md=fns(migration);pd=fns(producer)
for name in ['v7_source_authority','v7_bind_base_source_closure','main_v7','BoundInputs']:
 check(seg(guard,gd[name])==seg(oldguard,og[name]),'held guard function byte conservation '+name)
for name in ['preflight_v7','verify_recipe','_v13_verify_current_recipe','v13_current_plan']:
 check(seg(outer,od[name])==seg(oldouter,oo[name]),'held outer function byte conservation '+name)
check(seg(guard,gd['_v13_verify_current_recipe'])==seg(migration,md['_v13_verify_current_recipe'])and seg(outer,od['_v13_verify_current_recipe'])==seg(migration,md['_v13_verify_current_recipe']),'guard/outer current recipe exact migration body')
current={str(R/row['path']):row['sha256']for row in deps['modules'].values()};cm=component['new_required_component_map_with_unresolved_peer_hash_null']
check(len(current)==len(deps['modules'])==len(deps['order'])==694,'complete current694 dependency plan domains')
check(len(plan['source_inputs'])==893 and len(cm)==901,'exact held893 source map and symbolic901 component')
for label,m in [('held_plan',plan['source_inputs']),('component901',cm),('historical_root1278',oldroot['checked_files']),('historical_peer1276',oldpeer['checked_files'])]:check(all(m.get(p)==h for p,h in current.items()),'all694 current source path/hash pairs in '+label)
check(len(oldroot['checked_files'])==1278 and len(oldpeer['checked_files'])==1276,'historical full checked-map sizes')
check(oldroot['independent_source_review']=={'path':str(C/'persistent-string-promotion-recovery-independent-source-review-v13.json'),'sha256':'6ab1a790d8219fcca4ccd64e9f76ee81f61186f8b50266230a8ba7753fe35968'},'historical root exact peer identity')
check(oldroot['source_review_passed']is True and oldpeer['source_review_passed']is True and oldroot['blocking_findings']==oldpeer['blocking_findings']==[],'historical combined source clearance roles retained as metadata')
for role,obj in [('historical_root',oldroot),('historical_peer',oldpeer)]:
 for key in ['execution_authorization','proof_acceptance','full_port_complete']:check(obj[key]is False,'historical no-authority '+role+' '+key)
# Resolve only literal assignments/path concatenations for guard component reconstruction.
def literal(node):
 if isinstance(node,ast.Name)and node.id=='CLOUD':return C
 if isinstance(node,ast.BinOp)and isinstance(node.op,ast.Div):return literal(node.left)/literal(node.right)
 return ast.literal_eval(node)
constants={t.id:literal(n.value)for n in ast.parse(guard).body if isinstance(n,ast.Assign)for t in n.targets if isinstance(t,ast.Name)and t.id in ['V7_PLAN','V7_PLAN_SHA','V7_OUTER','V7_OUTER_SHA','HELPERS']}
peer=component['unresolved_peer'];check(peer=={'path':str(C/'persistent-string-promotion-recovery-independent-source-review-v14.json'),'sha256':None},'future peer remains unresolved analysis-only null')
required={**plan['source_inputs'],str(constants['V7_PLAN']):constants['V7_PLAN_SHA'],str(constants['V7_OUTER']):constants['V7_OUTER_SHA'],str(E/'run-persistent-string-promotion-guard-v14.py'):sha(guard),peer['path']:None,**{str(C/(n+'.py')):h for n,h in constants['HELPERS'].items()}}
check(len(required)==898,'reconstructed explicit guard required component898')
check(all(p in cm and cm[p]==h for p,h in required.items()),'symbolic component901 contains every explicit guard required pair')
check(sum(h is None for h in required.values())==1,'only unresolved future peer prevents concrete guard requirement map')
offline=regression['derivation']['offline_helper_clearance_provenance'];check(len(offline)==5 and all(r['path']not in cm for r in offline.values()),'five offline repair provenance leaves not added to runtime component')
check(base_root['checked_inputs']==len(base_root['checked_files'])==986,'historical base recipe exact986 map remains explicit separate obligation')
check(recipe['producer']['sha256']==base['driver_sha256']=='0e7ad07f9dd7793d0dafed45026bcf71df2aff287386f9954a8e5a60d3590417','original frozen producer unchanged')
check(recipe['baseline_partial_result']['sha256']==base['partial_certificate_sha256']=='66f46c735d8d13b1565851f8d26a5ce6fa25e976f2dcf450d5b5e37cc2102ec3','same original partial583 certificate pin')
check(recipe['expected_reuse']==plan['expected_reuse']==577 and recipe['expected_fresh']==plan['expected_fresh']==117,'original577 reuse and117 fresh partition unchanged')
def cite(path,raw,defs,names):return {n:{'path':str(path),'line':defs[n].lineno,'end_line':defs[n].end_lineno,'body_sha256':sha(seg(raw,defs[n]).encode())}for n in names}
citations={'guard':cite(H/'held/guard-v14.py',guard,gd,['BoundInputs','v7_source_authority','v7_bind_base_source_closure','main_v7']),'outer':cite(H/'held/outer-v14.py',outer,od,['verify_recipe','preflight_v7','_v13_verify_current_recipe','v13_current_plan']),'producer':cite(Path(recipe['producer']['path']),producer,pd,['verify_origin','verify_modules','main'])}
findings=[{'id':'current694','conclusion':'All694 exact current source path/hash pairs are already present in held plan893 and component901, as well as historical root1278/peer1276. No current source-authority pin is removed by the proposed component.','basis':['guard v7_source_authority requires every plan.source_inputs pair','source plan dependency metadata exact694 membership comparison']},{'id':'guard_map','conclusion':'The guard requires a nonempty root checked map containing898 explicit pairs, including the future peer hash; it does not require equality to the historical1278 map or a hardcoded1278 count. It then binds every declared root checked pair. The901 artifact contains the symbolic898 requirement; its peer hash is null and it is not an issuable root map.','basis':['guard lines1720-1735','BoundInputs.map loops all declared entries']},{'id':'separate_history','conclusion':'Base V6 plan/source-review maps and exact986 V4 recipe map are independently bound through the existing Preparation/Pool/Loop historical views. They are not replaced by the new combined map. Outer preflight retains every guard-bound input in Snapshot.finish.','basis':['guard main_v7 lines1787-1791','guard v7_bind_base_source_closure1743-1762','outer preflight_v7 lines2355-2358']},{'id':'current_reads','conclusion':'The current recipe still requires all694 source rows/order and6675 edges, unchanged producer/original origin/resource policy, and unwrapped snapshot.file calls for every current source. Those physical read obligations remain distinct from source-review map authority.','basis':['outer _v13_verify_current_recipe','migration exact body conservation']},{'id':'original583','conclusion':'The unchanged producer and original partial583 certificate remain exact pinned selectors;577 original reused/117 fresh remain fixed. Producer verify_origin delegates to the pinned partial certificate verifier, checks original metadata/copies/source/object receipts, and repeats origin/dependency checks around the recursive kernel audit. This audit reads only producer source, not original artifacts.','basis':['outer verify_recipe695-710','producer verify_origin104-162 and main244-258,340-360']},{'id':'scope_limit','conclusion':'This guard/current-source trace does not establish that all378 historical extra pairs are semantically removable, complete MAT/historical closure, final provider feasibility, or actual source/physical admission. Separate parent audits must cover those obligations. Existing SC retention is not treated as substitute authority.','basis':['task scope separation','component artifact explicitly describes minimum only']}]
report={'schema':'independent_guard_current_source_map_sufficiency_audit_v1','source_analysis_passed':True,'blocking_findings_within_guard_current694_scope':[],'check_count':len(checks),'checks':checks,'observed_source_metadata':observed,'findings':findings,'source_citations':citations,'current_source_count':694,'current_exact_membership':{'held_plan893':694,'component901':694,'old_root1278':694,'old_peer1276':694},'missing_current_source_pairs':{},'guard_required_symbolic_count':898,'component_count':901,'unresolved_peer':peer,'component_minus_guard_paths':sorted(set(cm)-set(required)),'five_offline_provenance_refs':offline,'historical_base_recipe_map_count':986,'original_partial583_certificate':recipe['baseline_partial_result'],'selected_original_producer':recipe['producer'],'expected_original_reuse':577,'expected_fresh':117,'all378_old_extra_pairs_removable_proved':False,'complete_MAT_historical_or_provider_sufficiency_proved':False,'current694_physical_bytes_rehashed':False,'original583_payload_or_certificate_read':False,'old15721_SC_retention_independently_rechecked_here':False,'operational_sources_imported_or_executed':False,'canonical_future_targets_probed_or_written':False,'actual_root_or_peer_authority_issued':False,'actual_capture_or_proof_executed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
out=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
with(HERE/'review.json').open('xb')as f:f.write(out)
print(json.dumps({'checks':len(checks),'review':{'path':str(HERE/'review.json'),'sha256':sha(out),'bytes':len(out)},'current694_missing':0,'symbolic_guard898_in_component901':True,'future_peer_resolved':False,'full_port_complete':False},sort_keys=True))
