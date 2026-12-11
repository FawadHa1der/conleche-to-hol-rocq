"""Bounded source/metadata V7 candidate derivation; no runtime or canonical write."""
import copy,hashlib,json,os,shlex
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-launch-source-v7';OLDH=E/'persistent-string-promotion-launch-source-v6';Q=E/'pool-copy0-v6-qed-factor-source-v1'
OLD='51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d';NEW='809b35b51e020483aad9ac3974c2cc761ea264c09a866a567f3e13945f9c0617';CHECKED={};OUT={};CHECKS=[]
def need(v,m):
 if not v:raise ValueError(m)
 CHECKS.append(m)
def sha(b):return hashlib.sha256(b).hexdigest()
def raw(p,h):
 p=Path(p);need(p.is_relative_to(R) and p.resolve(strict=True)==p and p.stat().st_size<=16*1024**2,'bounded repository input');b=p.read_bytes();need(sha(b)==h,'source/metadata pin');CHECKED[str(p)]=h;return b
def doc(p,h):return json.loads(raw(p,h))
def ref(p,h):return {'path':str(p),'sha256':h}
def emit(p,j):
 b=(json.dumps(j,sort_keys=True,indent=2)+'\n').encode();need(str(p) not in OUT,'unique additive output');OUT[str(p)]=b;return ref(p,sha(b))
def main():
 oldplanref=ref(C/'persistent-string-promotion-linux-dependencies-v6.json','6af111ba39961a98a347bcfaa86c7795d48ab4f3cbacdf95f9dd3e2e73d1b1f9');oldpinsref=ref(C/'persistent-string-promotion-linux-source-pins-v6.json','91599ccf9b8d00652b937ea8dbd6ff0812f7c57da22f9dda2b896d40922518d6')
 oldplan=doc(oldplanref['path'],oldplanref['sha256']);oldpins=doc(oldpinsref['path'],oldpinsref['sha256']);old=doc(C/'persistent-string-promotion-launch-candidate-v6.json','6cb5364ce529e1e9ecb998cbc873891d7785840c0b01355c05faa38cf6d21ca1')
 load=lambda r:doc(r['path'],r['sha256'])
 oldrecipe=load(old['concrete_recipe']);oldrequest=load(old['expected_request']);oldsub=load(old['pending_source_substitution']);olddelta=load(old['source_delta']);oldreuse=load(old['reuse_derivation']);origin=load(oldreuse['original_origin_metadata'])
 failure_ref=ref(C/'persistent-string-promotion-v6-failure-root-metadata-disposition-v1.json','d73d4192bf085996e2a7603ac35bc06857aff9b5b3d211620fc50724f60cab37');failure=load(failure_ref)
 before=raw(Q/'before.v',OLD);candidate=raw(Q/'AguaLArenaPoolCopy0.v',NEW);need(raw(R/'rocq/AguaLArenaPoolCopy0.v',OLD)==before,'current canonical5167 preserved')
 a=before.index(b'Proof.');b=before.index(b'Qed.',a)+4;c=candidate.index(b'Qed.',a)+4;need(before[:a]==candidate[:a] and before[b:]==candidate[c:],'only first proof body changes')
 freeze_ref=ref(Q/'freeze.json','4cdd841ae83fb47da8db9d6e3d3fe90679da6a5dbf353b3c41a73f094e224fa5');load(freeze_ref)
 plan=copy.deepcopy(oldplan);pins=copy.deepcopy(oldpins);need(plan['modules']['AguaLArenaPoolCopy0']['sha256']==pins['AguaLArenaPoolCopy0']==OLD,'old Pool binding');plan['modules']['AguaLArenaPoolCopy0']['sha256']=NEW;pins['AguaLArenaPoolCopy0']=NEW
 need(plan['schema']==1 and len(plan['modules'])==len(pins)==plan['module_count']==694,'694 schema retained');need(sum(len(x['imports']) for x in plan['modules'].values())==6675,'6675 edges retained')
 need([x for x in pins if pins[x]!=oldpins[x]]==['AguaLArenaPoolCopy0'],'only one source pin differs')
 for name,row in plan['modules'].items():
  need(row['sha256']==pins[name],'plan/pin agreement')
  need(row==oldplan['modules'][name] if name!='AguaLArenaPoolCopy0' else {**row,'sha256':OLD}==oldplan['modules'][name],'all source paths/imports conserved')
 need(plan['order']==oldplan['order'] and plan['targets']==oldplan['targets'] and len(plan['targets'])==8,'order and eight targets conserved')
 eligible=origin['origin_candidate_metadata'];need(len(eligible)==577 and len(origin['excluded_original_modules'])==6 and 'AguaLArenaPoolCopy0' not in eligible,'original583 metadata scope')
 reuse=[];reuse_set=set()
 for name in plan['order']:
  row=plan['modules'][name];oldrow=eligible.get(name)
  if oldrow and oldrow['source_sha256']==row['sha256'] and oldrow['imports']==row['imports'] and all(dep in reuse_set for dep in row['imports']):reuse.append(name);reuse_set.add(name)
 fresh=[name for name in plan['order'] if name not in reuse_set]
 need(reuse==oldreuse['reuse_in_new_topological_order'] and fresh==oldreuse['fresh_compile_in_order'] and len(reuse)==577 and len(fresh)==117,'same ordered577 original reuse117 fresh')
 planref=emit(C/'persistent-string-promotion-linux-dependencies-v7.json',plan);pinsref=emit(C/'persistent-string-promotion-linux-source-pins-v7.json',pins)
 sub=copy.deepcopy(oldsub);sub.update(schema='persistent_string_promotion_v7_pending_source_substitution_v1',candidate_effective_sha256=NEW,candidate_source=ref(Q/'AguaLArenaPoolCopy0.v',NEW),observed_canonical_sha256=OLD,repair_freeze=freeze_ref,retained_before_source=ref(Q/'before.v',OLD));subref=emit(H/'pending-source-substitution.json',sub)
 delta=copy.deepcopy(olddelta);delta.update(schema='persistent_string_promotion_v7_source_delta_v1',new_pins=pinsref,new_plan=planref,old_pins=oldpinsref,old_plan=oldplanref,old_source_sha256=OLD,new_source_sha256=NEW,pending_source_substitution=subref);deltaref=emit(H/'source-delta.json',delta)
 reuse_record=copy.deepcopy(oldreuse);reuse_record.update(schema='persistent_string_promotion_v7_source_only_reuse_derivation_v1',algorithm='Same source/import equality and dependency-closed selection as V6, recomputed from bounded original583 metadata; no native source/object or receipt chain read.',prior_metadata=old['reuse_derivation'],reuse_in_new_topological_order=reuse,fresh_compile_in_order=fresh);reuse_record['failed_v6_artifacts_reusable']=False;reuseref=emit(H/'original583-reuse-derivation.json',reuse_record)
 build='/workspace/.proof-native/linux-persistent-string-promotion-v7';request=copy.deepcopy(oldrequest);request.update(build=build,plan=planref['path'],source_pins=pinsref['path']);requestref=emit(H/'expected-request.json',request)
 need({k:v for k,v in request.items() if k not in ('build','plan','source_pins')}=={k:v for k,v in oldrequest.items() if k not in ('build','plan','source_pins')},'only three request path fields change')
 argv=old['command_argv'][:]
 for key,val in [('--plan',planref['path']),('--source-pins',pinsref['path']),('--build',build)]:argv[argv.index(key)+1]=val
 destinations={'boundary_outputs':str(E/'persistent-string-promotion-boundary-bindings-v7'),'build':build,'log':'/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v7.log','outer_evidence':str(E/'persistent-string-promotion-actual-launch-v7')}
 recipe=copy.deepcopy(oldrecipe);recipe.update(schema='persistent_string_promotion_v7_inert_recipe_v1',expected_request=requestref,pending_source_substitution=subref,pins=pinsref,plan=planref,producer_argv=argv,producer_shell_rendering_for_review_only=shlex.join(argv),fresh_build=build,proposed_boundary_outputs=destinations['boundary_outputs'],proposed_outer_evidence=destinations['outer_evidence'],proposed_outer_log=destinations['log']);reciperef=emit(H/'concrete-launch-recipe.json',recipe)
 out=copy.deepcopy(old);out.update(schema='persistent_string_promotion_v7_recovery_source_plan_v1',plan=planref,pins=pinsref,command_argv=argv,concrete_recipe=reciperef,expected_request=requestref,destinations=destinations,pending_source_substitution=subref,source_delta=deltaref,reuse_derivation=reuseref,source_generator_lineage=ref(Path(__file__).resolve(),sha(Path(__file__).read_bytes())),status='inert_pending_V6_preservation_canonical_promotion_and_fresh_dispatch')
 out['actual_anchors']={(k.replace('v5_','v6_',1) if k.startswith('v5_') else k.replace('v6_','v7_',1) if k.startswith('v6_') else k):None for k in old['actual_anchors']}
 del out['reported_v5_progress'];out['reported_v6_progress']={'completed':failure['compile_markers'],'failed_module':failure['failed_module'],'failed_session':failure['actual_tool_session'],'fresh_compiled':failure['fresh_compile_markers'],'kernel_audit_performed':False,'reported_by':failure_ref,'reused_original':failure['reuse_markers'],'terminal_chunk':'8aa122'};out['failed_v6_generation_reusable_or_accepted']=False
 out['runtime_dependencies']=['Bind the preserved whole failed V6 generation70628 and independently reviewed root unusable-as-origin disposition.','Obtain independent/root actual candidate review and root canonical promotion809b; verify all694 current sources against V7 pins.','Extend exact history with all proof/preservation/diagnostic jobs, every receipt and all task controls; retain null sessions.','Retarget existing reviewed guard/outer/materializer to V7 recipe/fresh destinations without changing validators, limits or shared lock.','Perform complete physical capture, fresh process-group/control absence, independent boundary review and fresh root one-shot gate.','Revalidate original583 origin lineage; reuse exactly577 original modules, freshly compile117, run both coqdep passes and recursive kernel audit694. Diagnostic artifacts remain unusable as origins.']
 need(len(out['actual_anchors'])==11 and all(v is None for v in out['actual_anchors'].values()),'eleven future anchors null');need(out['resource_contract']==old['resource_contract']==recipe['resource_contract']==request['resource_contract'],'resource profiles unchanged')
 for key in ('ready','actual_job_started','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete','current_canonical_matches_candidate_pins','current_process_union_established','proof_lock_acquired','proof_tools_executed'):need(out[key] is False,'inert candidate '+key)
 outref=emit(C/'persistent-string-promotion-launch-candidate-v7.json',out)
 report={'schema':'persistent_string_promotion_v7_bounded_source_derivation_v1','candidate':outref,'checked_files':CHECKED,'checks':CHECKS,'checks_passed':True,'all694_source_bytes_rehashed':False,'native_payloads_or_generated_sources_read':False,'canonical_source_modified':False,'all_original_artifact_or_receipt_chains_replayed':False,'new_plan':planref,'new_pins':pinsref,'source_modules':694,'import_edges':6675,'original_baseline':583,'expected_reuse':577,'expected_fresh':117,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False};emit(H/'source-derivation.json',report)
 need(all(not Path(p).exists() and not Path(p).is_symlink() for p in OUT),'all output paths unused')
 for p,b in OUT.items():
  with Path(p).open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 print(json.dumps({'candidate':outref,'plan':planref,'pins':pinsref,'expected_request':requestref,'recipe':reciperef,'outputs':len(OUT),'checked_inputs':len(CHECKED),'checks':len(CHECKS),'full_port_complete':False},sort_keys=True))
if __name__=='__main__':main()
