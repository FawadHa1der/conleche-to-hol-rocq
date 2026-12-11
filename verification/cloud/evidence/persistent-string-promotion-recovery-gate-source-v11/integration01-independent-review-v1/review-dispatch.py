"""Independent inert guard/outer/plan source conservation; no dispatch."""
import ast,copy,datetime,hashlib,json,re
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v11';O=Path(__file__).parent
checked={};checks=[]
def read(p,h=None):
 p=Path(p);b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h,(str(p),d,h);checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
def check(n,v):assert v,n;checks.append(n)
def defs(s):
 nodes=[n for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))];assert len(nodes)==len({n.name for n in nodes})
 return {n.name:ast.get_source_segment(s,n)for n in nodes}
def assigns(s):return {n.targets[0].id:ast.dump(n,include_attributes=False)for n in ast.parse(s).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
oldg=read(E/'run-persistent-string-promotion-guard-v10.py','a90388f86cb6221976e3562a3162756edccfa8e508809e96f88ce7cfb933154a').decode();newg=read(E/'run-persistent-string-promotion-guard-v11.py','582ff6cf0e2640a768235bcdf5d9d195dd2ade43137f37b171c7c50737aa58ea').decode()
oldo=read(E/'launch-persistent-string-promotion-actual-v10.py','790d5c14700c0746ba3578c870171632a3f58c6612402ce49c21e694aafda2e7').decode();newo=read(E/'launch-persistent-string-promotion-actual-v11.py','f9cf4cf01a45b497a28a1de88deb114c8fd54e7895e44c3c75fe40c8ad266152').decode()
migration=read(H/'source_migration.py','acd8f18fc7a561196bc0b4eec6b6198732d0200230f62afc998695c94ff7417f').decode();helper=read(H/'recovery_operational_v11.py','df8bb6ce5aeab71a49c9ce675f7655a7e1bf6d791cb016cecddc7298585d56b1')
check('embedded migration exact once in guard and outer',newg.count(migration)==1 and newo.count(migration)==1)
check('root component copies exact frozen originals',migration.encode()==read(H/'draft02/source_migration_v11.draft.py',checked[str(H/'source_migration.py')]) and helper==read(H/'draft02/recovery_operational_v11.draft.py',checked[str(H/'recovery_operational_v11.py')]))
og,ng,oo,no=map(defs,(oldg,newg,oldo,newo))
check('guard only two original functions change',{k for k in og if ng.get(k)!=og[k]}=={'main_v7','v7_source_authority'})
check('outer only two original functions change',{k for k in oo if no.get(k)!=oo[k]}=={'main_v7','preflight_v7'})
ga,gb,oa,ob=map(assigns,(oldg,newg,oldo,newo))
check('guard only six original assignments change',{k for k in ga if gb.get(k)!=ga[k]}=={'V7_MODULES','V7_OUTER','V7_OUTER_SHA','V7_PLAN','V7_PLAN_SHA','V7_REVIEW'})
check('outer only two original assignments change',{k for k in oa if ob.get(k)!=oa[k]}=={'V7_PLAN','V7_PLAN_SHA'})
check('no old functions or assignments removed',set(og)<=set(ng)and set(oo)<=set(no)and set(ga)<=set(gb)and set(oa)<=set(ob))
expected=og['v7_source_authority'].replace('persistent_string_promotion_recovery_root_source_review_v10','persistent_string_promotion_recovery_root_source_review_v11')
check('guard source authority only reviewed version literal changes',expected==ng['v7_source_authority'])
before="provenance=v10_provenance(probe,v10_doc(probe,gate['post_disposition_history']))\n    v7_bind_base_source_closure(V10HistoricalSourceView(probe,'bound',provenance));probe.finish()"
after="history=v10_doc(probe,gate['post_disposition_history'])\n    loop_provenance=v10_provenance(probe,history);pool_provenance=v11_pool_provenance(probe,history)\n    historical_pool=V11PoolHistoricalSourceView(probe,'bound',pool_provenance)\n    v7_bind_base_source_closure(V10HistoricalSourceView(historical_pool,'bound',loop_provenance));probe.finish()"
assert og['main_v7'].count(before)==1
expected=og['main_v7'].replace('persistent_string_promotion_recovery_source_plan_v10','persistent_string_promotion_recovery_source_plan_v11').replace(before,after)
check('guard exact new provenance and nested historical view callsite only',expected==ng['main_v7'])
before="history=v10_doc(snapshot,gate['post_disposition_history']);provenance=v10_provenance(snapshot,history)\n    plan,recipe=v10_verify_current_recipe(snapshot,v7plan,plan,provenance)"
after="history=v10_doc(snapshot,gate['post_disposition_history'])\n    loop_provenance=v10_provenance(snapshot,history);pool_provenance=v11_pool_provenance(snapshot,history)\n    plan,recipe=v11_verify_current_recipe(snapshot,v7plan,plan,loop_provenance,pool_provenance)"
assert oo['preflight_v7'].count(before)==1
expected=oo['preflight_v7'].replace('persistent_string_promotion_recovery_source_plan_v10','persistent_string_promotion_recovery_source_plan_v11').replace(before,after)
for name in ('BUILD','LOG','OUT'):expected=re.sub(r'\bV10_'+name+r'\b','V11_'+name,expected)
check('outer preflight exact migration and V6 destination changes only',expected==no['preflight_v7'])
expected=oo['main_v7']
for name in ('BUILD','LOG','OUT'):expected=re.sub(r'\bV10_'+name+r'\b','V11_'+name,expected)
expected=re.sub(r'\bv10_save\(','v11_save(',expected)
check('outer supervised main only fresh destinations and saver change',expected==no['main_v7'])
check('new saver same exclusive write fsync contract',no['v11_save']==oo['v10_save'].replace('def v10_save(','def v11_save(').replace('(V10_OUT/name)','(V11_OUT/name)'))
plan=doc(C/'persistent-string-promotion-launcher-candidate-v11.json','5dc538339ccb3f91b84a94fb17ddae280ca55b84555ed380a1988944ac71176e')
old=doc(C/'persistent-string-promotion-launcher-candidate-v10.json','a00b9adec7310d61dc34be81f20cfa4b6b995af12998e7c8253ab596d14f53eb')
recipe=doc(C/'persistent-string-promotion-launch-candidate-v6.json','6cb5364ce529e1e9ecb998cbc873891d7785840c0b01355c05faa38cf6d21ca1')
changed={k for k in old if old[k]!=plan.get(k)};expected_keys={'schema','source_root_review_path','source_root_review_schema','current_recipe','recipe','command_argv','resource_contract','concrete_recipe','destinations','expected_request_sha256','modules','accepted_design','source_inputs'}
check('plan old field deltas closed',changed<=expected_keys and set(plan)-set(old)=={'static_provenance','historical_pool_source_migration'})
for key in ('base_plan','actual_anchors','historical_source_migration','full_port_complete','proof_acceptance','execution_authorization','compiler_launch_authorized','ready'):
 check('plan original field retained '+key,plan[key]==old[key])
check('all18 runtime anchors remain null',len(plan['actual_anchors'])==18 and all(v is None for v in plan['actual_anchors'].values()))
check('exact current V6 recipe descriptor',plan['recipe']==plan['current_recipe']=={'path':str(C/'persistent-string-promotion-launch-candidate-v6.json'),'sha256':checked[str(C/'persistent-string-promotion-launch-candidate-v6.json')]} )
for key in ('command_argv','resource_contract','concrete_recipe'):check('current recipe exact '+key,plan[key]==recipe[key])
check('source plan resource contract unchanged from V10',plan['resource_contract']==old['resource_contract'])
check('only recovery helper module changes',{k for k in old['modules']if plan['modules'][k]!=old['modules'][k]}=={'recovery'}and plan['modules']['recovery']=={'path':str(H/'recovery_operational_v11.py'),'sha256':checked[str(H/'recovery_operational_v11.py')]})
changed_oldpins={p for p,h in old['source_inputs'].items()if plan['source_inputs'].get(p)!=h}
check('old physical source declarations change only canonical Pool',changed_oldpins=={str(R/'rocq/AguaLArenaPoolCopy0.v')})
deps=doc(recipe['plan']['path'],recipe['plan']['sha256']);pins=doc(recipe['pins']['path'],recipe['pins']['sha256'])
check('694 module6675 edge declarations retained',len(deps['modules'])==len(pins)==len(deps['order'])==694 and sum(len(v['imports'])for v in deps['modules'].values())==6675)
check('all694 declarations match V6 dependency rows',all(row['sha256']==pins[n]==plan['source_inputs'][str(R/row['path'])]for n,row in deps['modules'].items()))
check('Loop9b retained and current Pool5167 selected',pins['AguaLArenaPoolCopy0']=='51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d'and pins['AguaLArenaPoolCopy0Loop']=='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6')
for path,digest in [(str(H/'source_migration.py'),checked[str(H/'source_migration.py')]),(str(H/'recovery_operational_v11.py'),checked[str(H/'recovery_operational_v11.py')])]:check('current source declared '+Path(path).name,plan['source_inputs'][path]==digest)
read(Path(__file__))
result={'schema':'promotion_v11_independent_dispatch_source_review_v1','reviewer':'gen5_actual_peer_resume','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'guard_outer_plan_review_passed':True,'blocking_findings':[],'checks_passed':len(checks),'checks':checks,'checked_files':checked,'scope':'Exact inert guard/outer/plan source conservation, component bytes and caller interfaces; current source hashes are compared as metadata declarations, not dereferenced. Existing resource, live scan, one-shot expiry, serial lock and terminal behavior retained by exact function/delta comparison. Materializer and combined final freeze remain separately reviewable.','materializer_review_passed':False,'combined_source_review_passed':False,'actual_current_source_payloads_rehashed':False,'actual_runtime_or_proof_executed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=O/'dispatch-review.json'
with p.open('x')as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checks_passed':len(checks),'combined_source_review_passed':False,'full_port_complete':False}))
