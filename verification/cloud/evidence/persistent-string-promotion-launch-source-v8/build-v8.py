"""Bounded source-only V8 replay derivation; no native/canonical/runtime writes."""
import copy,hashlib,json,os,shlex,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-launch-source-v8';OLDH=E/'persistent-string-promotion-launch-source-v7';Q=E/'name-string-preparation-v7-syntax-candidate-v1'
MODULE='AguaLArenaNameStringPromotionPreparation';OLD='a7debe5c5dd6c16bbbd344cb089bb72ce6bd52c17e6045a00dec6a70964f0f4e';NEW='ce2fa82a44048cf90fb3a6ce463321bcea5db737f8f5c8d7e570c7a67afae4d7'
CHECKED={};OUT={};CHECKS=[]
def need(v,m):
 if not v:raise ValueError(m)
 CHECKS.append(m)
def sha(b):return hashlib.sha256(b).hexdigest()
def raw(p,h):
 p=Path(p);s=p.lstat();need(p.is_relative_to(R)and p.resolve(strict=True)==p and stat.S_ISREG(s.st_mode)and s.st_size<=16*2**20,'bounded repository source/metadata '+str(p));b=p.read_bytes();need(len(b)==s.st_size and sha(b)==h,'exact source/metadata pin '+str(p));CHECKED[str(p)]=h;return b
def doc(p,h):return json.loads(raw(p,h))
def ref(p,h):return {'path':str(p),'sha256':h}
def emit(p,j):
 need(p.parent in (C,H),'only owned fresh metadata outputs');b=(json.dumps(j,sort_keys=True,indent=2,allow_nan=False)+'\n').encode();need(str(p)not in OUT,'unique additive output');OUT[str(p)]=b;return ref(p,sha(b))
def main():
 oldref=ref(C/'persistent-string-promotion-launch-candidate-v7.json','183ed42735688f875bb58e58bc84b6473ce6462b536bc7f2eed061658be8d1f2');old=doc(oldref['path'],oldref['sha256'])
 load=lambda r:doc(r['path'],r['sha256'])
 oldplanref=old['plan'];oldpinsref=old['pins'];oldplan=load(oldplanref);oldpins=load(oldpinsref);oldrecipe=load(old['concrete_recipe']);oldrequest=load(old['expected_request']);oldsub=load(old['pending_source_substitution']);olddelta=load(old['source_delta']);oldreuse=load(old['reuse_derivation']);origin=load(oldreuse['original_origin_metadata'])
 oldgenerator=ref(OLDH/'build-v7.py','c32b1f31bd597c1f07ad0c84cea675cdf0f37b41f05c09a7395f590f3b413d39');raw(oldgenerator['path'],oldgenerator['sha256'])
 oldpeer=ref(OLDH/'independent-review/review.json','c446fff70e7b4be74cf45a1a40e5e9f4a2d713be06075801caefbe5c42ecaa41');load(oldpeer)
 oldmanifest=ref(OLDH/'manifest.json','2210ddd86e22030ee63d74e83e84002c1ddeaa051b5a6e2265f5d798360ab4dc');load(oldmanifest)
 failure_ref=ref(C/'persistent-string-promotion-v7-failure-root-metadata-disposition-v1.json','e7b5515cdc1ea5c249836999ed8c10b3c02cf55eefa6d3b31980f94989ba9834');failure=load(failure_ref)
 need(failure['actual_tool_session']==48634 and failure['actual_tool_terminal_exit_code']==1 and failure['compile_markers']==692 and failure['reuse_markers']==577 and failure['fresh_compile_markers']==115 and failure['failed_module']==MODULE and failure['kernel_audit_performed']is False,'exact retained V7 failed progress only')
 rootrepair=ref(C/'name-string-preparation-v7-syntax-root-source-review-v1.json','81d3d0c9744f7a9552b28fcdeb18e76d31305348bde712dfb2342de753ac16c8');review=load(rootrepair)
 need(review['source_review_passed']is True and review['blocking_findings']==[]and review['candidate']==ref(Q/(MODULE+'.v'),NEW)and review['compiler_checked']is False,'root source-only syntax review')
 peerrepair=review['independent_review'];load(peerrepair)
 before=raw(Q/'before.v',OLD);candidate=raw(Q/(MODULE+'.v'),NEW);canonical=R/'rocq'/(MODULE+'.v')
 need(raw(canonical,OLD)==before,'current canonical a7de remains old and is not labeled candidate-matching')
 insertion=review['insertion_byte_offset'];need(insertion==6334 and candidate==before[:insertion]+b']'+before[insertion:],'only one reviewed closing bracket inserted')
 freeze_ref=ref(Q/'freeze.json','f8f4e89bf5feb503fe58c9a2230005dd04c4bda571a1d1df9a4f1747bd7f1f3c');load(freeze_ref)
 plan=copy.deepcopy(oldplan);pins=copy.deepcopy(oldpins);need(plan['modules'][MODULE]['sha256']==pins[MODULE]==OLD,'old preparation binding');plan['modules'][MODULE]['sha256']=NEW;pins[MODULE]=NEW
 need(plan['schema']==1 and len(plan['modules'])==len(pins)==plan['module_count']==694,'694 module schema conserved');need(sum(len(v['imports'])for v in plan['modules'].values())==6675,'6675 import edges conserved')
 need([n for n in pins if pins[n]!=oldpins[n]]==[MODULE],'only preparation source hash changes')
 for name,row in plan['modules'].items():
  need(row['sha256']==pins[name],'plan/pin agreement '+name)
  need(row==oldplan['modules'][name]if name!=MODULE else {**row,'sha256':OLD}==oldplan['modules'][name],'source path/import conservation '+name)
 need(plan['order']==oldplan['order']and plan['targets']==oldplan['targets']and len(plan['targets'])==8,'same topological order and eight targets')
 need(pins['AguaLArenaPoolCopy0']=='809b35b51e020483aad9ac3974c2cc761ea264c09a866a567f3e13945f9c0617'and pins['AguaLArenaPoolCopy0Loop']=='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6','prior Pool and Loop repairs retained')
 eligible=origin['origin_candidate_metadata'];need(len(eligible)==577 and len(origin['excluded_original_modules'])==6 and MODULE not in eligible,'original583 bounded metadata eligibility')
 reuse=[];reuse_set=set()
 for name in plan['order']:
  row=plan['modules'][name];r=eligible.get(name)
  if r and r['source_sha256']==row['sha256']and r['imports']==row['imports']and all(dep in reuse_set for dep in row['imports']):reuse.append(name);reuse_set.add(name)
 fresh=[name for name in plan['order']if name not in reuse_set]
 need(reuse==oldreuse['reuse_in_new_topological_order']and fresh==oldreuse['fresh_compile_in_order']and len(reuse)==577 and len(fresh)==117 and MODULE in fresh,'same ordered577 original reuses and117 fresh modules')
 planref=emit(C/'persistent-string-promotion-linux-dependencies-v8.json',plan);pinsref=emit(C/'persistent-string-promotion-linux-source-pins-v8.json',pins)
 sub=copy.deepcopy(oldsub);sub.update(schema='persistent_string_promotion_v8_pending_source_substitution_v1',module=MODULE,canonical_path=str(canonical),candidate_effective_sha256=NEW,candidate_source=ref(Q/(MODULE+'.v'),NEW),observed_canonical_sha256=OLD,repair_freeze=freeze_ref,retained_before_source=ref(Q/'before.v',OLD),root_syntax_source_review=rootrepair,independent_syntax_source_review=peerrepair,whole_failed_v7_preservation_pending=True,root_canonical_promotion_pending=True)
 for k in ('canonical_promoted','current_canonical_matches_candidate_pins','execution_authorization','proof_acceptance','full_port_complete','ready'):need(sub[k]is False,'pending substitution false '+k)
 subref=emit(H/'pending-source-substitution.json',sub)
 delta=copy.deepcopy(olddelta);delta.update(schema='persistent_string_promotion_v8_source_delta_v1',only_changed_module=MODULE,new_pins=pinsref,new_plan=planref,old_pins=oldpinsref,old_plan=oldplanref,old_source_sha256=OLD,new_source_sha256=NEW,pending_source_substitution=subref,unchanged_PoolCopy0_sha256=pins['AguaLArenaPoolCopy0']);deltaref=emit(H/'source-delta.json',delta)
 reuse_record=copy.deepcopy(oldreuse);reuse_record.update(schema='persistent_string_promotion_v8_source_only_reuse_derivation_v1',algorithm='Same original583 source/import equality and dependency-closed selection as V7, recomputed from bounded original583 metadata; no original artifact, receipt-chain or native payload reads.',prior_metadata=old['reuse_derivation'],reuse_in_new_topological_order=reuse,fresh_compile_in_order=fresh,failed_v7_artifacts_reusable=False,diagnostic_artifacts_reusable=False)
 reuseref=emit(H/'original583-reuse-derivation.json',reuse_record)
 build='/workspace/.proof-native/linux-persistent-string-promotion-v8';request=copy.deepcopy(oldrequest);request.update(build=build,plan=planref['path'],source_pins=pinsref['path']);requestref=emit(H/'expected-request.json',request)
 need({k:v for k,v in request.items()if k not in ('build','plan','source_pins')}=={k:v for k,v in oldrequest.items()if k not in ('build','plan','source_pins')},'only three expected request paths changed')
 argv=old['command_argv'][:]
 for key,val in [('--plan',planref['path']),('--source-pins',pinsref['path']),('--build',build)]:need(argv.count(key)==1,'unique producer option '+key);argv[argv.index(key)+1]=val
 oldargv=old['command_argv'];changed_indexes=[i for i,(a,b)in enumerate(zip(argv,oldargv))if a!=b];need(len(argv)==len(oldargv)and changed_indexes==sorted(oldargv.index(k)+1 for k in ('--plan','--source-pins','--build')),'only three producer argv path values changed')
 destinations={'boundary_outputs':str(E/'persistent-string-promotion-boundary-bindings-v8'),'build':build,'log':'/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v8.log','outer_evidence':str(E/'persistent-string-promotion-actual-launch-v8')}
 recipe=copy.deepcopy(oldrecipe);recipe.update(schema='persistent_string_promotion_v8_inert_recipe_v1',expected_request=requestref,pending_source_substitution=subref,pins=pinsref,plan=planref,producer_argv=argv,producer_shell_rendering_for_review_only=shlex.join(argv),fresh_build=build,proposed_boundary_outputs=destinations['boundary_outputs'],proposed_outer_evidence=destinations['outer_evidence'],proposed_outer_log=destinations['log'])
 need(recipe['shared_proof_lock']==oldrecipe['shared_proof_lock']=='/workspace/.proof-linux/proof.lock','shared proof lock unchanged');reciperef=emit(H/'concrete-launch-recipe.json',recipe)
 out=copy.deepcopy(old);out.update(schema='persistent_string_promotion_v8_recovery_source_plan_v1',plan=planref,pins=pinsref,command_argv=argv,concrete_recipe=reciperef,expected_request=requestref,destinations=destinations,pending_source_substitution=subref,source_delta=deltaref,reuse_derivation=reuseref,source_generator_lineage=ref(Path(__file__).resolve(),sha(Path(__file__).read_bytes())),status='inert_pending_whole_V7_preservation_root_canonical_promotion_and_fresh_dispatch')
 out['actual_anchors']={(k.replace('v6_','v7_',1)if k.startswith('v6_')else k.replace('v7_','v8_',1)if k.startswith('v7_')else k):None for k in old['actual_anchors']}
 del out['reported_v6_progress'];out['reported_v7_progress']={'completed':692,'failed_module':MODULE,'failed_session':48634,'fresh_compiled':115,'kernel_audit_performed':False,'reported_by':failure_ref,'reused_original':577,'command_receipts':118};out['failed_v7_generation_reusable_or_accepted']=False;out['diagnostic_artifacts_reusable_or_accepted']=False
 out['runtime_dependencies']=['Bind the preserved whole failed V7 generation48634 and independent/root unusable-as-origin dispositions; current bounded failure metadata is not whole-archive acceptance.','Obtain root canonical promotion of the reviewed one-bracket candidatece2fa82a; current canonical remainsa7de and all694 current source bytes must later match V8 pins.','Extend exact history with all proof/preservation/diagnostic jobs, every receipt and all task controls; retain genuine null sessions.','Only after complete new history, derive and independently clear fresh guard/outer/materializer source for V8 recipe and destinations without changing validators, resource limits or shared lock. No V13 gate or launcher is created by this packet.','Perform complete physical capture, fresh process-group/control absence, independent boundary review and a fresh root one-shot gate.','Revalidate original583 origin lineage; reuse exactly577 original modules, freshly compile117, run both coqdep passes and recursive kernel audit694. All failed generations and diagnostic artifacts remain unusable as origins.']
 need(len(out['actual_anchors'])==11 and all(v is None for v in out['actual_anchors'].values()),'eleven future anchors remain null')
 need(out['resource_contract']==old['resource_contract']==recipe['resource_contract']==request['resource_contract'],'every resource profile/exception unchanged')
 for key in ('ready','actual_job_started','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete','current_canonical_matches_candidate_pins','current_process_union_established','proof_lock_acquired','proof_tools_executed'):need(out[key]is False,'inert candidate '+key)
 for generation in (4,5,6,7):need(out['failed_v'+str(generation)+'_generation_reusable_or_accepted']is False and reuse_record['failed_v'+str(generation)+'_artifacts_reusable']is False,'failed generation excluded '+str(generation))
 need(out['baseline_partial_result']==old['baseline_partial_result']and request['partial_result_sha256']==old['baseline_partial_result']['sha256']=='66f46c735d8d13b1565851f8d26a5ce6fa25e976f2dcf450d5b5e37cc2102ec3','original583 only origin anchor unchanged')
 outref=emit(C/'persistent-string-promotion-launch-candidate-v8.json',out)
 report={'schema':'persistent_string_promotion_v8_bounded_source_derivation_v1','candidate':outref,'predecessor_candidate':oldref,'predecessor_generator':oldgenerator,'predecessor_independent_review':oldpeer,'predecessor_manifest':oldmanifest,'syntax_root_review':rootrepair,'checked_files':CHECKED,'checks':CHECKS,'checks_passed':True,'all694_source_bytes_rehashed':False,'native_payloads_or_generated_sources_read':False,'canonical_source_modified':False,'all_original_artifact_or_receipt_chains_replayed':False,'new_plan':planref,'new_pins':pinsref,'source_modules':694,'import_edges':6675,'original_baseline':583,'expected_reuse':577,'expected_fresh':117,'whole_failed_v7_preservation_pending':True,'root_canonical_promotion_pending':True,'new_runtime_history_constructed':False,'new_guard_outer_gate_created':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False};emit(H/'source-derivation.json',report)
 need(all(not Path(p).exists()and not Path(p).is_symlink()for p in OUT),'all owned output paths unused')
 for p,b in OUT.items():
  with Path(p).open('xb')as f:f.write(b);f.flush();os.fsync(f.fileno())
 print(json.dumps({'candidate':outref,'plan':planref,'pins':pinsref,'expected_request':requestref,'recipe':reciperef,'outputs':len(OUT),'checked_inputs':len(CHECKED),'checks':len(CHECKS),'full_port_complete':False},sort_keys=True))
if __name__=='__main__':main()
