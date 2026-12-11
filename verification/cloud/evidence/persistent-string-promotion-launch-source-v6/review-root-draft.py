"""Review inert V6 source metadata; no canonical promotion or runtime admission."""
import datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-launch-source-v6';checked={}
def raw(p,d=None):
 p=Path(p);b=p.read_bytes();s=hashlib.sha256(b).hexdigest();assert d is None or s==d,(str(p),s,d);checked[str(p)]=s;return b
def doc(p,d=None):return json.loads(raw(p,d))
def descriptor(v):return doc(v['path'],v['sha256'])
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
manifest=doc(H/'manifest.json','fb87f99361b91a7f81d259d2ddb6adc474dcfb977017c2491d23f8e293341abf')
for p,d in manifest['checked_files'].items():raw(p,d)
doc(H/'freeze.json','b07dd763cc9e06e928c5c5a7e92981405d9fd3271a82c7f52123ccb899a61f01')
peerp=C/'persistent-string-promotion-launch-independent-source-review-v6.json';peer=doc(peerp,'b87f216d6130846fe27e71401663e705fb2354a04d3f72030d9d172c6f69b10c');assert peer['source_review_passed']is True and peer['blocking_findings']==[]
for p,d in peer['checked_files'].items():raw(p,d)
old=doc(C/'persistent-string-promotion-launch-candidate-v5.json','339c584bc8f92fbcebcdb35f7928c67702e8601dcd33625d983b0655d4466dde');new=doc(C/'persistent-string-promotion-launch-candidate-v6.json','6cb5364ce529e1e9ecb998cbc873891d7785840c0b01355c05faa38cf6d21ca1')
op,np=descriptor(old['plan']),descriptor(new['plan']);oh,nh=descriptor(old['pins']),descriptor(new['pins'])
assert new['source_modules']==new['expected_recursive_kernel_modules']==old['source_modules']==694 and new['import_edges']==old['import_edges']==6675
assert new['expected_reuse']==old['expected_reuse']==577 and new['expected_fresh']==old['expected_fresh']==117
assert set(op)==set(np)and op['order']==np['order']and op['targets']==np['targets']and len(np['modules'])==694
assert {k for k in oh if oh[k]!=nh[k]}=={'AguaLArenaPoolCopy0'}and set(oh)==set(nh)
assert oh['AguaLArenaPoolCopy0']=='31b28fa5d3ce18ed663188c376c601727b74afc568075b0997d8c0092a0dc280' and nh['AguaLArenaPoolCopy0']=='51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d'
assert nh['AguaLArenaPoolCopy0Loop']==oh['AguaLArenaPoolCopy0Loop']=='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6'
for k,row in op['modules'].items():
 expected=dict(row)
 if k=='AguaLArenaPoolCopy0':expected['sha256']=nh[k]
 assert np['modules'][k]==expected
for k in ['resource_contract','producer','baseline_partial_result']:assert new[k]==old[k]
assert new['command_argv']==[s.replace('-v5','-v6')for s in old['command_argv']]
assert new['destinations']=={k:v.replace('-v5','-v6')for k,v in old['destinations'].items()}
anchors={'canonical_promotion','complete_post_disposition_history','fresh_one_shot_gate','fresh_root_absence','independent_final_boundary_review','v5_independent_preservation_review','v5_preservation_collections','v5_root_preservation_disposition','v5_whole_generation_manifest','v6_guard_source_review','v6_outer_source_review'}
assert set(new['actual_anchors'])==anchors and all(v is None for v in new['actual_anchors'].values())
for k in ['ready','actual_job_started','compiler_launch_authorized','execution_authorization','proof_lock_acquired','proof_tools_executed','current_canonical_matches_candidate_pins','current_process_union_established','failed_v4_generation_reusable_or_accepted','failed_v5_generation_reusable_or_accepted','proof_acceptance','full_port_complete']:assert new[k]is False
for k in ['pending_source_substitution','reuse_derivation','concrete_recipe','expected_request','source_delta']:descriptor(new[k])
raw(E/'pool-copy0-body-reduction-repair-source-v1/after/AguaLArenaPoolCopy0.v',nh['AguaLArenaPoolCopy0']);raw(Path(__file__).resolve())
record={'schema':'persistent_string_promotion_v6_inert_root_draft_review_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checked_files':dict(sorted(checked.items())),'candidate':ref(C/'persistent-string-promotion-launch-candidate-v6.json'),'independent_source_review':ref(peerp),'source_review_passed':True,'blocking_findings':[],'module_count':694,'import_edges':6675,'accepted_baseline_reuse_count':577,'fresh_compile_count':117,'exact_single_pending_source_substitution_verified':True,'graph_order_imports_resources_producer_and_original_origin_unchanged':True,'current_canonical_sources_physically_checked_by_this_helper':False,'canonical_promotion_performed':False,'destinations_probed':False,'actual_job_started':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
out=C/'persistent-string-promotion-launch-root-draft-review-v6.json';b=(json.dumps(record,indent=2,sort_keys=True)+'\n').encode();out.open('xb').write(b);print(json.dumps({'root_review':{'path':str(out),'sha256':hashlib.sha256(b).hexdigest()},'checked_files':len(checked),'source_review_passed':True,'full_port_complete':False}))
