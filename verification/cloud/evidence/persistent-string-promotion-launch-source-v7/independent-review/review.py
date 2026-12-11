"""Independent bounded V7 source/metadata review. No target source execution."""
import ast,copy,hashlib,json,shlex
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-launch-source-v7';O=H/'independent-review';V6=E/'persistent-string-promotion-launch-source-v6'
Q=E/'pool-copy0-v6-qed-factor-source-v1'
OLD='51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d'
NEW='809b35b51e020483aad9ac3974c2cc761ea264c09a866a567f3e13945f9c0617'
POOL='AguaLArenaPoolCopy0'; CHECKED={};SIZES={};CHECKS=[]
def need(v,n):
    if not v: raise AssertionError(n)
    CHECKS.append(n)
def same(a,b):return json.dumps(a,sort_keys=True,allow_nan=False)==json.dumps(b,sort_keys=True,allow_nan=False)
def raw(path,expected=None):
    p=Path(path)
    need(p.is_relative_to(C) and p.resolve(strict=True)==p and p.suffix in ('.json','.py','.v'),'bounded repository source/metadata path '+str(p))
    need(p.stat().st_size<=16*2**20,'16MiB cap '+str(p))
    b=p.read_bytes();h=hashlib.sha256(b).hexdigest()
    if expected is not None:need(h==expected,'SHA256 '+str(p))
    need(str(p) not in CHECKED or CHECKED[str(p)]==h,'immutable reread '+str(p))
    CHECKED[str(p)]=h;SIZES[str(p)]=len(b);return b
def doc(path,expected=None):return json.loads(raw(path,expected))
def load(r):return doc(r['path'],r['sha256'])
def ref(p):return {'path':str(p),'sha256':CHECKED[str(p)]}
def emit(name,d):
    p=O/name;b=(json.dumps(d,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
    with p.open('xb') as f:f.write(b)
    return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def main():
    raw(Path(__file__))
    old=doc(C/'persistent-string-promotion-launch-candidate-v6.json','6cb5364ce529e1e9ecb998cbc873891d7785840c0b01355c05faa38cf6d21ca1')
    new=doc(C/'persistent-string-promotion-launch-candidate-v7.json','183ed42735688f875bb58e58bc84b6473ce6462b536bc7f2eed061658be8d1f2')
    op,os=load(old['plan']),load(old['pins']);np,ns=load(new['plan']),load(new['pins'])
    need(CHECKED[new['plan']['path']]=='1931ac4152624fb3b60c6081b2a22a96550c516c8f1d1031bfce7ff2fb4588bd','fixed V7 plan pin')
    need(CHECKED[new['pins']['path']]=='fef512b242b9237cd8b8f9dc079d0df294677ba1ac0a4a63c19b55190d24ea1c','fixed V7 source pins')
    expected=copy.deepcopy(op);expected['modules'][POOL]['sha256']=NEW
    ep=copy.deepcopy(os);ep[POOL]=NEW
    need(same(np,expected) and same(ns,ep),'entire plan and pin maps exactly one Pool SHA delta')
    need(op['modules'][POOL]['sha256']==os[POOL]==OLD,'Pool predecessor source')
    need(type(np['schema']) is int and np['schema']==1 and set(np)==set(op),'numeric schema and complete plan keys conserved')
    need(np['module_count']==len(np['modules'])==len(np['order'])==len(set(np['order']))==len(ns)==694,'694 unique complete module domain')
    need(set(np['order'])==set(np['modules'])==set(ns),'order/module/pin domains equal')
    need(len(np['targets'])==8 and same(np['targets'],op['targets']),'eight exact targets')
    need(sum(len(v['imports']) for v in np['modules'].values())==6675,'6675 import edges')
    seen=set()
    for n in np['order']:
        row=np['modules'][n]
        need(set(row)=={'path','sha256','imports'} and row['sha256']==ns[n],'exact module row and pin '+n)
        need(set(row['imports'])<=seen,'topological dependency closure '+n);seen.add(n)
    need(ns['AguaLArenaPoolCopy0Loop']=='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6','Loop source retained')
    osub,nsub=load(old['pending_source_substitution']),load(new['pending_source_substitution'])
    before=raw(nsub['retained_before_source']['path'],OLD);after=raw(nsub['candidate_source']['path'],NEW)
    need(len(after)==6337,'candidate source byte length')
    a=before.index(b'Proof.');b=before.index(b'Qed.',a)+4;c=after.index(b'Qed.',a)+4
    need(before[:a]==after[:a] and before[b:]==after[c:],'imports/statements/model and second proof unchanged')
    qfreeze=load(nsub['repair_freeze'])
    need(qfreeze['candidate']['sha256']==NEW,'repair freeze candidate binding')
    esub=copy.deepcopy(osub);esub.update(schema='persistent_string_promotion_v7_pending_source_substitution_v1',candidate_effective_sha256=NEW,candidate_source=ref(Path(nsub['candidate_source']['path'])),observed_canonical_sha256=OLD,repair_freeze=ref(Path(nsub['repair_freeze']['path'])),retained_before_source=ref(Path(nsub['retained_before_source']['path'])))
    need(same(nsub,esub),'complete pending substitution exact')
    od,nd=load(old['source_delta']),load(new['source_delta'])
    ed=copy.deepcopy(od);ed.update(schema='persistent_string_promotion_v7_source_delta_v1',old_plan=old['plan'],old_pins=old['pins'],new_plan=new['plan'],new_pins=new['pins'],old_source_sha256=OLD,new_source_sha256=NEW,pending_source_substitution=new['pending_source_substitution'])
    need(same(nd,ed),'complete source delta exact')
    oreuse,nreuse=load(old['reuse_derivation']),load(new['reuse_derivation']);origin=load(oreuse['original_origin_metadata'])
    eligible=origin['origin_candidate_metadata']
    need(origin['original_reviewed_modules']==583 and len(eligible)==577 and len(origin['excluded_original_modules'])==6,'original583 eligible577 excluded6')
    need(POOL not in eligible,'Pool never reused from original baseline')
    reused=[];rs=set()
    for n in np['order']:
        row=np['modules'][n];prior=eligible.get(n)
        if prior and prior['source_sha256']==row['sha256'] and set(prior['imports'])==set(row['imports']) and set(row['imports'])<=rs:reused.append(n);rs.add(n)
    fresh=[n for n in np['order'] if n not in rs]
    need(len(reused)==577 and len(fresh)==117 and same(reused,oreuse['reuse_in_new_topological_order']) and same(fresh,oreuse['fresh_compile_in_order']),'independently recomputed complete ordered577/117 vectors')
    need(same(nreuse['reuse_in_new_topological_order'],reused) and same(nreuse['fresh_compile_in_order'],fresh),'V7 complete reuse/fresh vectors exact')
    er=copy.deepcopy(oreuse);er.update(schema='persistent_string_promotion_v7_source_only_reuse_derivation_v1',algorithm='Same source/import equality and dependency-closed selection as V6, recomputed from bounded original583 metadata; no native source/object or receipt chain read.',prior_metadata=old['reuse_derivation']);er['failed_v6_artifacts_reusable']=False
    need(same(nreuse,er),'complete source-only reuse derivation exact')
    oq,nq=load(old['expected_request']),load(new['expected_request'])
    eq=copy.deepcopy(oq);eq.update(build='/workspace/.proof-native/linux-persistent-string-promotion-v7',plan=new['plan']['path'],source_pins=new['pins']['path'])
    need(same(nq,eq) and {k for k in nq if not same(nq[k],oq[k])}=={'build','plan','source_pins'},'request exactly three path changes and identical typed other fields')
    for k in ('compile_seconds','compile_rss_gib','audit_seconds','audit_rss_gib','reserve_gib'):need(type(nq[k]) is float,'request float '+k)
    need(type(nq['source_root']) is list and len(nq['source_root'])==1,'request source_root list retained')
    argv=old['command_argv'][:]
    for flag,value in [('--plan',new['plan']['path']),('--source-pins',new['pins']['path']),('--build',nq['build'])]:argv[argv.index(flag)+1]=value
    need(same(argv,new['command_argv']),'exact argv with three substitutions')
    destinations={'boundary_outputs':str(E/'persistent-string-promotion-boundary-bindings-v7'),'build':nq['build'],'log':'/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v7.log','outer_evidence':str(E/'persistent-string-promotion-actual-launch-v7')}
    need(same(new['destinations'],destinations),'four proposed generation7 destinations exact')
    oc,nc=load(old['concrete_recipe']),load(new['concrete_recipe'])
    ec=copy.deepcopy(oc);ec.update(schema='persistent_string_promotion_v7_inert_recipe_v1',expected_request=new['expected_request'],pending_source_substitution=new['pending_source_substitution'],pins=new['pins'],plan=new['plan'],producer_argv=argv,producer_shell_rendering_for_review_only=shlex.join(argv),fresh_build=nq['build'],proposed_boundary_outputs=destinations['boundary_outputs'],proposed_outer_evidence=destinations['outer_evidence'],proposed_outer_log=destinations['log'])
    need(same(nc,ec),'complete recipe exact including unchanged guards resources Python and lock')
    need(same(new['resource_contract'],old['resource_contract']) and same(nc['resource_contract'],nq['resource_contract']) and same(nq['resource_contract'],old['resource_contract']),'all four resource contracts identical')
    need(same(new['producer'],old['producer']) and same(nc['producer'],old['producer']),'producer descriptor unchanged; producer not executed')
    failure=load(new['reported_v6_progress']['reported_by'])
    need(CHECKED[new['reported_v6_progress']['reported_by']['path']]=='d73d4192bf085996e2a7603ac35bc06857aff9b5b3d211620fc50724f60cab37','root generation6 disposition exact')
    terminal_ref=failure['retained_copies'][str(E/'persistent-string-promotion-gate-materialization-root-launch-v6/guard-tool-terminal-collection.json')]
    terminal=load(terminal_ref)
    need(terminal['tool_result']['chunk_id']=='8aa122' and terminal['tool_result']['exit_code']==1 and terminal['session_id']==70628 and terminal['direct_tool_terminal_collected'] is True,'literal terminal8aa122 from retained actual collection')
    need(failure['actual_tool_terminal_exit_code']==1 and failure['kernel_audit_performed'] is False and failure['failed_generation_reusable_or_accepted'] is False,'generation6 failure remains unaccepted and unaudited')
    progress={'completed':failure['compile_markers'],'failed_module':failure['failed_module'],'failed_session':failure['actual_tool_session'],'fresh_compiled':failure['fresh_compile_markers'],'kernel_audit_performed':failure['kernel_audit_performed'],'reported_by':new['reported_v6_progress']['reported_by'],'reused_original':failure['reuse_markers'],'terminal_chunk':terminal['tool_result']['chunk_id']}
    need(same(progress,new['reported_v6_progress']),'entire reported_v6_progress independently derived')
    need(progress['completed']==689 and progress['reused_original']==577 and progress['fresh_compiled']==112 and progress['failed_session']==70628,'reported source progress counts')
    anchors=['canonical_promotion','complete_post_disposition_history','fresh_one_shot_gate','fresh_root_absence','independent_final_boundary_review','v6_independent_preservation_review','v6_preservation_collections','v6_root_preservation_disposition','v6_whole_generation_manifest','v7_guard_source_review','v7_outer_source_review']
    need(same(new['actual_anchors'],dict.fromkeys(anchors)),'exact eleven future null anchors')
    need(set(new)==set(old)-{'reported_v5_progress'}|{'reported_v6_progress','failed_v6_generation_reusable_or_accepted'},'complete candidate key conservation')
    changed={'schema','status','source_generator_lineage','plan','pins','concrete_recipe','expected_request','command_argv','destinations','pending_source_substitution','source_delta','reuse_derivation','actual_anchors','runtime_dependencies'}
    for k in set(old)-changed-{'reported_v5_progress'}:need(same(new[k],old[k]),'candidate unchanged field '+k)
    need(new['schema']=='persistent_string_promotion_v7_recovery_source_plan_v1' and new['status']=='inert_pending_V6_preservation_canonical_promotion_and_fresh_dispatch','V7 inert candidate schema/status')
    need(len(new['runtime_dependencies'])==6 and all(type(x) is str for x in new['runtime_dependencies']) and 'Diagnostic artifacts remain unusable as origins.' in new['runtime_dependencies'][-1],'six pending runtime dependencies retain diagnostic origin exclusion')
    for k in ('ready','actual_job_started','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete','current_canonical_matches_candidate_pins','current_process_union_established','proof_lock_acquired','proof_tools_executed','failed_v4_generation_reusable_or_accepted','failed_v5_generation_reusable_or_accepted','failed_v6_generation_reusable_or_accepted'):need(new[k] is False,'inert false flag '+k)
    source=raw(new['source_generator_lineage']['path'],new['source_generator_lineage']['sha256'])
    need(new['source_generator_lineage']['path']==str(H/'build-v7.py') and hashlib.sha256(source).hexdigest()=='c32b1f31bd597c1f07ad0c84cea675cdf0f37b41f05c09a7395f590f3b413d39','frozen source generator identity')
    tree=ast.parse(source);imports=[]
    for n in ast.walk(tree):
        if isinstance(n,ast.Import):imports.extend(x.name for x in n.names)
        if isinstance(n,ast.ImportFrom):imports.append(n.module)
    need(set(imports)=={'copy','hashlib','json','os','shlex','pathlib'},'source imports limited to metadata/filesystem utilities')
    forbidden={'exec','eval','compile','__import__','system','popen','run','Popen','check_call','check_output'}
    names=[n.func.id if isinstance(n.func,ast.Name) else n.func.attr if isinstance(n.func,ast.Attribute) else '' for n in ast.walk(tree) if isinstance(n,ast.Call)]
    need(not forbidden.intersection(names),'no operational process/compiler/dynamic-code calls in candidate source')
    deriv=doc(H/'source-derivation.json','59b33e4d56c448aaa9a3ebfdb6322f522863c3f8fb4ad37edfc3168fb1398411')
    need(deriv['checks_passed'] is True and len(deriv['checked_files'])==14,'author bounded14-input derivation')
    for k in ('all694_source_bytes_rehashed','native_payloads_or_generated_sources_read','canonical_source_modified','all_original_artifact_or_receipt_chains_replayed','execution_authorization','proof_acceptance','full_port_complete'):need(deriv[k] is False,'honest bounded author scope '+k)
    canonical=str(R/'rocq/AguaLArenaPoolCopy0.v')
    need(deriv['checked_files'][canonical]==OLD and canonical not in CHECKED,'canonical observation retained as author-only metadata')
    for p,h in deriv['checked_files'].items():
        if p!=canonical:raw(p,h)
    manifest=doc(H/'manifest.json','2210ddd86e22030ee63d74e83e84002c1ddeaa051b5a6e2265f5d798360ab4dc')
    freeze=doc(H/'freeze.json','348fa64e230576e2d1f30d88dde3c6439979bc8953f68100ece2395cfe593d30')
    need(manifest['file_count']==len(manifest['checked_files'])==len(manifest['file_sizes'])==11,'author manifest exactly eleven files')
    expected_files={str(H/x) for x in ['build-v7.py','concrete-launch-recipe.json','expected-request.json','original583-reuse-derivation.json','pending-source-substitution.json','source-delta.json','source-derivation.json','source-generation-tool-return.json']}|{str(C/f'persistent-string-promotion-{x}-v7.json') for x in ['launch-candidate','linux-dependencies','linux-source-pins']}
    need(set(manifest['checked_files'])==expected_files,'complete finite author manifest domain')
    for p,h in manifest['checked_files'].items():need(len(raw(p,h))==manifest['file_sizes'][p],'author manifest byte size '+p)
    need(same(freeze['manifest'],ref(H/'manifest.json')) and same(freeze['source_candidate'],ref(C/'persistent-string-promotion-launch-candidate-v7.json')),'final author freeze bindings')
    need(freeze['actual_anchors_all_null'] is True and freeze['source_modules']==694 and freeze['expected_reuse']==577 and freeze['expected_fresh']==117,'freeze conservation summary')
    for d in (manifest,freeze):
        for k in ('execution_authorization','proof_acceptance','full_port_complete'):need(d[k] is False,'author sealed false '+k)
    for p,h in list(CHECKED.items()):raw(p,h)
    out={'schema':'persistent_string_promotion_v7_candidate_independent_source_review_v1','source_metadata_review_passed':True,'findings':[],'candidate':ref(C/'persistent-string-promotion-launch-candidate-v7.json'),'author_manifest':ref(H/'manifest.json'),'author_freeze':ref(H/'freeze.json'),'checked_files':dict(sorted(CHECKED.items())),'checked_file_sizes':dict(sorted(SIZES.items())),'check_count':len(CHECKS),'checks':CHECKS,'source_modules':694,'import_edges':6675,'target_count':8,'original_baseline':583,'eligible_original_rows':577,'excluded_original_rows':6,'expected_reuse':577,'expected_fresh':117,'ordered_reuse_vector_sha256':hashlib.sha256(json.dumps(reused,separators=(',',':')).encode()).hexdigest(),'ordered_fresh_vector_sha256':hashlib.sha256(json.dumps(fresh,separators=(',',':')).encode()).hexdigest(),'future_anchors_null':11,'source_delta':{'module':POOL,'before':OLD,'after':NEW},'reported_v6_progress':progress,'author_source_review':'Read and AST inspected only. All writes are exclusive new declared candidate outputs; raw reads are bounded pinned repository source/metadata. No target import or main execution.','canonical_source_bytes_independently_read':False,'all694_source_bytes_rehashed':False,'native_payloads_or_generated_sources_read':False,'target_source_or_producer_executed':False,'runtime_destinations_probed':False,'current_absence_claim':False,'compiler_launch_authorized':False,'execution_authorization':False,'proof_acceptance':False,'origin_acceptance':False,'full_port_complete':False,'scope':'Bounded immutable source and finite JSON metadata conservation only; does not authorize canonical promotion, preparation, dispatch or origin reuse.'}
    r=emit('review.json',out)
    print(json.dumps({'review':r,'checks':len(CHECKS),'checked_files':len(CHECKED),'source_metadata_review_passed':True,'full_port_complete':False},sort_keys=True))
if __name__=='__main__':main()
