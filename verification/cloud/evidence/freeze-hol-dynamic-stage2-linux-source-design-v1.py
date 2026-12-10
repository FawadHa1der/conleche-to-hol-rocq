"""Freeze only the finite retained-source G04 inventory/design. No launch implementation."""
import hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';L=R/'verification/logs';O=C/'evidence/hol-dynamic-stage2-linux-source-design-v1'
READS={}
def sha(b):return hashlib.sha256(b).hexdigest()
def require(x,m):
 if not x:raise ValueError(m)
def read(p,expected=None):
 require(p.is_relative_to(R)and p.resolve()==p and p.suffix in('.json','.py','.ml','.md'),'retained source path')
 s=p.stat();identity=[s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns]
 require(stat.S_ISREG(s.st_mode)and s.st_nlink==1,'regular source')
 b=p.read_bytes();t=p.stat();require(identity==[t.st_dev,t.st_ino,t.st_mode,t.st_nlink,t.st_size,t.st_mtime_ns,t.st_ctime_ns],'source identity')
 row={'sha256':sha(b),'bytes':len(b),'identity':identity}
 require(expected is None or sha(b)==expected,'source pin '+str(p));require(str(p)not in READS or READS[str(p)]==row,'source changed')
 READS[str(p)]=row;return b
def obj(p,expected=None):return json.loads(read(p,expected))
def ref(p):
 b=read(p);return {'path':str(p.relative_to(R)),'sha256':sha(b),'bytes':len(b)}
def write(p,data):
 with p.open('x')as f:json.dump(data,f,indent=2,sort_keys=True);f.write('\n')
def main():
 read(Path(__file__).resolve())
 prior=obj(O/'supplement-input-pins.json')
 for path,row in prior.items():
  b=read(Path(path),row['sha256']);require(READS[path]['identity']==row['identity'],'prior input identity changed '+path)
 inv=obj(O/'inventory.json','2d702c62a256542c92e2f44ba98e1a659f4a8d7886579a234dd45f3a77f32b01')
 sup=obj(O/'dependency-and-export-supplement.json','ba13a7dfb0a71b1b38e7f6a01b820b3ca3c16a7f9164e56bb5b9bcfe7af484d4')
 contract=obj(O/'exact-audit-contract.json');frame=obj(C/'hol-remaining100-toolchain-frame-v1.json');plan=obj(C/'remaining100-linux-plan-v3.json')
 doc=ref(C/'HOL_DYNAMIC_STAGE2_LINUX_SOURCE_DESIGN_V1.md')
 historical_parent=obj(L/'hol-native-dynamic-restore-stage2-proof-parent-lineage-v1.json')
 audit_source=R/'verification/logs/hol-native-dynamic-restore-stage2-export-audit-v1.ml'
 src=read(audit_source).decode()
 markers=[('original_exact_export_cardinality','List.length actual_exports <> 146'),('exact_closed_expected_actual','not (aconv expected (concl th))'),('declaration_universal_closure','list_mk_forall (frees parsed,parsed)'),('witness_hypotheses','open registration witness'),('generated_definition_lower_bound','if delta < 18'),('old_definitions_order','prior definition conclusions/order changed'),('rewrites_order','changed basic rewrite conclusions/order'),('ordered_axioms','changed ordered axiom conclusions'),('new_definitions_closed','nonclosed generated definition'),('old_types_constants_membership','prior type/constant registry changed'),('exact_type_delta','unexpected datatype registry delta'),('independent_delta_review','independent_delta_review_pending=true')]
 anchors=[]
 for label,marker in markers:
  require(marker in src,'audit source anchor');start=src.index(marker);line=src[:start].count('\n')+1
  anchors.append({'obligation':label,'source':str(audit_source.relative_to(R)),'source_sha256':sha(src.encode()),'line':line,'exact_marker':marker})
 for local in sup['local_qualified_names_excluded_from_provider_candidates']:
  anchors.append({'obligation':'local functor parameter, not provider','source':local['source'],'source_sha256':inv['all373_source_facts'][local['unit']]['sha256'],'line':local['line'],'exact_marker':local['exact_local_binder']})
 two=['Native_dynamic_restore_stage2_admission','Native_dynamic_restore_stage2_server']
 loads=[]
 for row in inv['loads']:
  item={k:row[k]for k in ('order','unit','source','sha256','bytes')}
  item.update({'future_Linux_source_policy':'separately reviewed process-control successor'if row['unit']in two else 'exact original bytes','future_Linux_source_sha256':None if row['unit']in two else row['sha256'],'actual_fresh_Linux_CMI_sha256':None,'actual_fresh_Linux_CMO_sha256':None})
  loads.append(item)
 libnames=('lib/ocaml/dynlink/dynlink.cma','lib/ocaml/dynlink/dynlink.cmi','lib/ocaml/unix/unix.cma')
 providers={n:frame['files'][n]for n in libnames}
 links=[r for r in plan['recipe']if r['label']=='link'];require(len(links)==1,'unique prior link recipe')
 library_names=[x for x in links[0]['command']if x.endswith('.cma')];require(library_names==['unix.cma','zarith.cma'],'prior library order')
 source_audit={'schema':'hol_dynamic_stage2_linux_source_audit_v1','scope':'finite retained source and historical metadata only','source_anchors':anchors,'checks':{'original35_source_hashes_and_bytes_match':True,'original31_arrays_exact146_name_value_pairs':True,'auditor31_array_qualifications_and_order_exact':True,'auditor146_quotation_payloads_exact':True,'all146_export_and37_declaration_quotations_in_exact_sources':True,'all373_sources_match_existing_reconstruction_pins':True,'all242_sources_match_retained_accepted_receipt':True,'all100_sources_match_conditional_source_contract':True,'historical446_project_set_equals_conditional342':True,'stage2_and_stage3_HOL100_source_intersections_empty':True,'combined373_source_relation_topological':True,'ancestor152_expansion_has_no_unclassified_provider_name':True,'local_Checker_classification_from_four_exact_binders':True,'all32_historical_signature_donor_sources_hash_checked':True,'all32_stage3_sources_hash_checked':True,'all13_later_target_sources_hash_checked':True,'all_prior_input_bytes_and_identity_rechecked':True},'scope_limits':['No theorem quotation parsed or checked by HOL; no CMI/CMO or installed toolchain was read.','The373 source relation and152 ancestor set do not certify future compiled global/signature closure.','Old runtime/signature metadata and Mac hashes are provenance only, never permission to reuse artifacts.','The stage2 exact-audit-contract runtime_acceptance field is copied historical policy: its18-parent/481 clauses are translated explicitly to fresh Linux lineage/R0+35 in this design, not asserted as Linux facts.','The12 auditor source anchors and4 local binder anchors are source observations, not mathematical proof acceptance.'],'proof_acceptance':False,'full_port_complete':False}
 write(O/'source-audit.json',source_audit)
 record={'schema':'hol_dynamic_stage2_linux_source_design_v1','status':'source inventory and bounded design frozen; independent and root review pending','document':doc,'inventory':ref(O/'inventory.json'),'dependency_and_export_supplement':ref(O/'dependency-and-export-supplement.json'),'exact_historical_audit_contract':ref(O/'exact-audit-contract.json'),'source_audit':ref(O/'source-audit.json'),'accepted_Linux_mathematical_prefix':242,'conditional_required_origin':{'mathematical_prefix':342,'accepted_result':None,'independent_acceptance':None,'root_acceptance':None,'actual_definition_delta':None,'full_state_terms_receipt':None,'actual_registry':None,'actual_object_provider_map':None,'condition':'Only bind after complete actual HOL100 result and independent/root acceptance; no running-job or marker inference'},'scope':{'unchanged_mathematical_sources':31,'unchanged_audit_controls':2,'reviewed_process_successors_needed':2,'new_baseline_bootstrap_sources':1,'new_compile_jobs_proposed':36,'exact_dynamic_load_count':35,'exact_closed_exports':146,'exact_declaration_pairs':37,'exact_registration_witnesses':46,'exact_source_axioms':3,'exact_new_type_pairs':contract['expected_new_types'],'actual_definition_delta':None,'actual_constant_delta':None,'kernel_definition_lower_bound_preserved':18,'all373_project_source_inventory':373,'direct_prior_project_requirements':39,'conservative_project_ancestors':152,'conditional100_ancestors':sup['conditional100_ancestors']},'ordered_loads':loads,'bootstrap':{'role':'one separate pre-stage2 baseline bootstrap; no mathematical initializer addition','source':None,'source_sha256':None,'link_recipe_origin':ref(C/'remaining100-linux-plan-v3.json'),'retained_prior_link_cma_order':library_names,'additional_library_requirement':'explicit authenticated Dynlink provider and complete closure','metadata_only_provider_rows':providers,'current_provider_byte_authentication':False,'expected_baseline_registry':None,'expected_post_registry_relation':'exact baseline R0 union exact35 target module names, with no extras or omissions','historical446_481_registry_identity_claimed':False,'historical18_parent_identity_claimed':False},'fresh_signature_policy':{'historical_CMI_CMO_reuse_allowed':False,'historical_declared_signature_CRC_target_allowed':False,'signature_stubs_or_CRC_patches_allowed':False,'new_extra_initializers_allowed':False,'all_fresh_CMI_CMO_self_and_import_CRC_checks_required':True,'complete_global_relocation_provider_audit_required':True,'fresh_signature_closure':None,'fresh_provider_closure':None,'historical_signature_only_sources':32,'historical_declared_cohort_interfaces':27,'historical_import_edges':14348,'historical_import_units':590,'historical_selected_interfaces':682,'historical_controller_selected_interfaces':688},'proposed_resource_policy_not_authorization':{'rss_group_cap_bytes':1073741824,'reserve_bytes':7516192768,'free_disk_floor_bytes':8589934592,'sampling_seconds':0.1,'compile_link_seconds':90,'metadata_seconds':30,'single_baseline_plus35_trial_seconds':1200,'whole_generation_seconds':7200,'fits_resources_claimed':False,'actual_host_cgroup_disk_observations':None,'no_automatic_bound_increase':True},'required_next_bounded_scope':['Independent and root review of this design.','Only after source authorization: implement finite preparer, exact source/metadata/receipt consumer, one baseline bootstrap and two process-control successors; preserve31+2 original source bytes.','Freeze full source/statement/load/protocol/provider/argv/environment/resource/lifetime map and pure refusal fixtures; review source before root launch authority.','Bind accepted342 origin and actual tool/provider frame only through separately authorized root preflight.','Fresh compile/metadata/link/replay, then independent term/registry/lifecycle audit and root acceptance; none authorized by this source design.'],'stage3':{'source_count':32,'exports':129,'declaration_bindings':19,'missing_original_interfaces':inv['stage3_original_missing_interfaces'],'current_recovered_original_CMI_bytes':None,'fresh_Linux_rebuild_is_distinct_provenance':True,'additional_provider_and_visibility_review_pending':True,'controls_implemented':False},'later13':{'target_count':13,'exports':77,'historical_additional_closure':1417,'closure_closed_by_stage2_plus_stage3':False},'preserved_history':{'historical_failure_and_memory_refusal_records_retained':True,'inventory_development_failures':sup['preserved_inventory_development_files'],'old_candidate_or_proof_records_modified':False,'failed_output_reuse_allowed':False},'compiler_or_HOL_executed':False,'actual_tool_provider_build_artifact_process_reads':False,'archive_or_network_or_lock_used':False,'driver_implemented':False,'implementation_authorized':False,'launch_authorized':False,'ready':False,'proof_acceptance':False,'full_port_complete':False}
 write(C/'hol-dynamic-stage2-linux-source-design-v1.json',record)
 ref(C/'hol-dynamic-stage2-linux-source-design-v1.json')
 for p,row in list(READS.items()):read(Path(p),row['sha256'])
 write(O/'freeze-input-pins.json',READS)
 files=[C/'hol-dynamic-stage2-linux-source-design-v1.json',C/'HOL_DYNAMIC_STAGE2_LINUX_SOURCE_DESIGN_V1.md',C/'evidence/inventory-hol-dynamic-stage2-linux-source-v1.py',C/'evidence/supplement-hol-dynamic-stage2-linux-source-v1.py',Path(__file__).resolve()]
 files += [O/n for n in ('inventory.json','exact-audit-contract.json','input-pins.json','dependency-and-export-supplement.json','supplement-input-pins.json','source-audit.json','freeze-input-pins.json')]
 files += [R/n for n in sup['preserved_inventory_development_files']]
 entries={str(p.relative_to(R)):{'sha256':sha(p.read_bytes()),'bytes':p.stat().st_size}for p in files}
 manifest={'schema':'hol_dynamic_stage2_linux_source_design_manifest_v1','files':entries,'frozen_input_count':len(READS),'all_input_bytes_and_identities_rechecked':True,'source_audit_checks':len(source_audit['checks']),'source_anchor_count':len(anchors),'no_compiler_or_runtime_or_artifact_access':True,'implementation_or_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
 write(O/'manifest.json',manifest)
 print(json.dumps({'record_sha256':sha((C/'hol-dynamic-stage2-linux-source-design-v1.json').read_bytes()),'document_sha256':doc['sha256'],'manifest_sha256':sha((O/'manifest.json').read_bytes()),'inputs':len(READS),'files':len(entries),'checks':len(source_audit['checks']),'anchors':len(anchors)}))
if __name__=='__main__':main()
