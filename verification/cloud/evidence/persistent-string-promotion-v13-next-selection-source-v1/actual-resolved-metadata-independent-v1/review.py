"""Validate pinned actual source-observation metadata, with no payload operations."""
import hashlib,json
from pathlib import Path
HERE=Path(__file__).parent
O=HERE.parent
R=Path('/workspace/conleche-to-hol-rocq')
C=R/'verification/cloud'
D=C/'evidence/persistent-string-promotion-boundary-selection-v11-draft'
OBS=D/'source-resolution-observation-v1'
F={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
checked={};checks=[]
def read(path,digest):
 b=Path(path).read_bytes();h=hashlib.sha256(b).hexdigest()
 assert h==digest,('exact authenticated metadata',str(path),h)
 checked[str(path)]=h;return b
def check(label,truth):
 assert truth,label
 checks.append(label)
def ref(path,digest):return {'path':str(path),'sha256':digest}
source=O/'build.draft03.py'
raw=read(source,'087c1d68b99a85766c0a03f0abae0d74f4e6f92575b2f3df120d132851fd9903')
read(O/'resolved-validator-independent-v1/review.json','f519fde1d283010294820a0451162c625d61c2bcdd380f61e8f27312ecc9a974')
read(O/'resolved-validator-independent-v1/source-manifest.json','e218c4b8ef33272c02a5ec394748b4e1b3e0c19953435ac3a79ca870e88d2d9b')
read(O/'resolved-validator-independent-v1/freeze.json','9ca644fa16f363eef1da7ae60bea10095c99f661648e6ada634284927ef177ff')
n={'__name__':'_reviewed_pure_metadata_validator'}
exec(compile(raw,str(source),'exec'),n)
observed_pins={'configuration.resolved.json':'1d47ddd19af8d8aacbdc5465e6a2eed2797fe0e27140be6a7218f1d43e75fa46','declaration.json':'3b38cf56142243822c0c69c8bcf7fc1a60e842eaa32f983c32b208f4d22e8447','provenance.json':'9e11559d8dbe671208b5c355428b4606221ed92080a2f458647362773d0047b4','stat-census.json':'125afcfd300e09973509d08ecf3c61f88b36c85789912b6f1f18912269e4e60b'}
docs={name:n['strict'](read(OBS/name,h))for name,h in observed_pins.items()}
config,decl,provenance,census=[docs[k]for k in ['configuration.resolved.json','declaration.json','provenance.json','stat-census.json']]
metadata={v['path']:read(v['path'],v['sha256'])for v in n['FIXED'].values()}
for anchors in [config['known_source_anchors'],config['pending_pre_selection_descriptors']]:
 for value in anchors.values():metadata[value['path']]=read(value['path'],value['sha256'])
template_ref=ref(D/'configuration.pending.json','de5e71e94ab02069aefc9642f0f11cbe37ea40c416f358431ac830fe10e9a865')
metadata[template_ref['path']]=read(template_ref['path'],template_ref['sha256'])
peer=ref(D/'assembler-independent-v1/review.json','29c5589cc11bd232194af8eef8c5f1725e99cc1b14195e0039881146d9ab2699')
root=ref(C/'persistent-string-promotion-v13-selection-planner-root-source-review-v2.json','bbdcf3cabf7161117a74dc456f8907d8f24ef26437a0156f17b6d48be38ec445')
role=ref(D/'role-static-contract-v1/contract-v1.json','26835a71806d796e19f684fa26e642ab660fa74d0637ace97c3f94f141801fa2')
expected_slots={'selection_assembler_source_peer':peer,'selection_assembler_source_root':root,'role_specific_pre_selection_static_contract':role}
for key,value in expected_slots.items():check('exact actual parameter '+key,config['pending_pre_selection_descriptors'][key]==value)
params={'schema':'promotion_v13_retry_resolved_selection_parameters_v1','driver_parameters':{'schema':'promotion_v13_retry_driver_parameters_v1','planner_root':root,'planner_peer':peer,**F},'role_contract':role,**F}
validation=n['validate_resolved_declaration'](params,metadata,config,decl)
check('actual declaration metadata validates',validation['source_only_validation_passed']is True)
check('actual selection count 15721',validation['selected_count']==decl['file_count']==census['file_count']==15721)
check('all15714 original pins and exact freeze retained',validation['old15714_pins_preserved']is validation['mandatory_freeze_selected']is True)
check('validator no runtime or proof authority',all(validation[k]is False for k in F)and validation['complete_final_U_K_R_admitted']is False)
check('initial H and necessary later K/R statements remain separate',validation['initial_SC_plus_H_count_fits']is True and validation['necessary_SC_plus_H_K_R_slots_before_other_U_fit']is True and validation['later_U_plus_K_R_requires_U_at_most']==16382)
check('ordinary history13/704/68 with genuine null',config['history']=={'authoritative_history_issued':False,'controls':68,'genuine_null_session_preserved':True,'jobs':13,'leaders':704})
check('observed advisory bytes only',census['physical_bytes']==1879160269 and census['exact_selected_payload_hashes_verified']is False and census['runtime_admission']is False and census['final_phase_budget_admitted']is False)
check('census neither payload proof nor final controls',all(census[k]is False for k in [*F,'selected_nonmetadata_payload_contents_read','generated_history_and_later_controls_counted','whole_map_identity_or_current_absence_accepted','python_heap_or_rss_bound_proved']))
check('provenance no runtime or proof authority',all(provenance[k]is False for k in [*F,'runtime_admission','complete_phase_budget_admitted','physical_identity_or_current_absence_accepted','selected_nonmetadata_payload_contents_read','concrete_runtime_binding_emitted','generated_history_or_binding_timestamp_emitted']))
check('provenance exact role',provenance['role_contract']==role)
check('provenance exact output descriptors',provenance['outputs']=={k:ref(OBS/k,observed_pins[k])for k in ['configuration.resolved.json','declaration.json','stat-census.json']})
driver=ref(D/'selection-resolution-source-v1/resolve.draft04.py','780033058be9a5faf693717368a776219128c70451ef03b721004fde85845c0d')
check('provenance exact reviewed driver',provenance['driver']==driver)
read(driver['path'],driver['sha256'])
check('provenance metadata census is exact planner set plus driver',provenance['source_metadata_read_pins']==decl['authenticated_source_metadata']|{driver['path']:driver['sha256']})
check('source observation outputs and reviewed driver not self-selected',all(str(OBS/k)not in decl['input_refs']for k in observed_pins)and driver['path']not in decl['input_refs'])
result={'schema':'promotion_v13_actual_resolved_metadata_independent_review_v1','source_review_passed':True,'actual_resolved_metadata_validation_passed':True,'blocking_findings':[],'selected_pure_validator':ref(source,checked[str(source)]),'parameters':params,'observed_metadata':{k:ref(OBS/k,h)for k,h in observed_pins.items()},'checks':checks,'check_count':len(checks),'validation_report':validation,'checked_files':dict(sorted(checked.items())),'selected_count':15721,'advisory_census_bytes':1879160269,'advisory_bytes_not_independently_statted':True,'selected_payloads_read_or_statted':False,'actual_consumers_or_proofs_executed':False,'root_source_observation_outputs_modified':False,'actual_target_writes':False,'runtime_admission':False,'complete_final_U_K_R_admitted':False,**F}
b=(json.dumps(result,sort_keys=True,indent=2)+'\n').encode()
with(HERE/'review.json').open('xb')as f:f.write(b)
print(json.dumps({'review':ref(HERE/'review.json',hashlib.sha256(b).hexdigest()),'checks':len(checks),'selected_count':15721,'advisory_bytes':1879160269,'payloads_read_or_statted':False,**F},sort_keys=True))
