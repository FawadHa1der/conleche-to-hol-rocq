#!/usr/bin/env python3
"""Bind actual held peer bytes to the conditional compact-root forecast."""
from pathlib import Path
import hashlib,json
R=Path('/workspace/conleche-to-hol-rocq');E=R/'verification/cloud/evidence'
O=E/'persistent-string-promotion-v13-g7-coherent-route-phase-analysis-v2/compact-root-addendum-v1'
pins={}
def sha(raw):return hashlib.sha256(raw).hexdigest()
def read(path,h):
 raw=path.read_bytes();assert sha(raw)==h,str(path)
 pins[str(path)]={'bytes':len(raw),'sha256':h};return raw
forecast=json.loads(read(O/'forecast-v1.json','0556ca9a4be2dc8bd5389a5c4f4923061dc133682f815ab735f014ddc3e0b30d'))
recipe=json.loads(read(E/'persistent-string-promotion-v13-g7-coherent-route-source-v2/independent-v1/combined-runtime-component-recipe-v2.json','d51de2af17eb9a62bddbf4f1fafdf34000a73ba18f1d9bc03d8aac2acac17d4d'))
held_path=E/'persistent-string-promotion-v14-combined-peer-held-v1/combined-peer.held.json'
held=read(held_path,'84dd7a0aa52e34116c5b3ada20ca52965c02149d2119d04c96521a8dd1086010')
peer=json.loads(held)
assert len(held)==138114
assert (json.dumps(peer,ensure_ascii=True,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()==held
assert peer['schema']=='persistent_string_promotion_recovery_independent_source_review_v13'
assert peer['checked_files']==recipe['component_resolved_content_pin_predictions'] and len(peer['checked_files'])==900
assert peer['source_review_passed'] is True and peer['blocking_findings']==[]
assert all(peer[k] is False for k in ['execution_authorization','runtime_admission','proof_acceptance','full_port_complete'])
canonical=forecast['pending_peer_path'];root=forecast['root_target_path']
assert canonical not in peer['checked_files'] and root not in peer['checked_files'] and str(held_path) not in peer['checked_files']
assert not set(recipe['excluded_offline_repair_paths']) & set(peer['checked_files'])
base=forecast['source_floor_before_peer_root_MAT_and_other_controls'];rootmax=forecast['conditional_root_encoded_upper_bytes']
assert (base,rootmax)==(1879911797,133101)
subtotal=base+len(held)+rootmax;remain=1947615720-subtotal
assert (subtotal,remain)==(1880183012,67432708)
report={
 'schema':'promotion_v13_held_peer_compact_root_conditional_accounting_v1','checked_source_metadata':pins,
 'source_metadata_analysis_passed':True,
 'held_peer':{'path':str(held_path),'sha256':sha(held),'bytes':len(held),'compact_encoding_verified':True,'checked_files_count':900},
 'held_peer_byte_identity_observed_here':True,'canonical_peer_target':canonical,
 'canonical_peer_placement_observed_here':False,'canonical_peer_sha256_accepted_here':None,
 'independent_semantic_peer_review_or_root_placement_reperformed_here':False,
 'future_root_record':{'path':root,'actual_sha256':None,'actual_recorded_utc':None,'actual_encoded_bytes':None,'conditional_encoded_upper_bytes':rootmax},
 'condition_for_using_held_peer_bytes_in_future_SC':'Root must independently clear and copy these exact held bytes to the declared canonical peer path. This accounting does not perform or accept that placement.',
 'condition_for_root_size':'The exact901 pair map (known900 plus actual canonical peer pin), closed10 schema, confirmed compact encoder/newline and<=32 unescaped ASCII UTC string must be retained.',
 'retained_SC_and_actual_four_source_bytes':base,
 'subtotal_with_exact_held_peer_before_root':base+len(held),
 'conditional_subtotal_with_root_upper_bytes':subtotal,
 'physical_equation':'P_next = 1879911797 + size(canonical_peer) + size(actual_root) + Z; only if exact held peer placement is accepted may size(canonical_peer)=138114 be substituted.',
 'Z_definition':'Exact disjoint new MAT9, MAT/selection/source-review and other runtime control inputs required by concrete readers; resolve same path/hash duplicates before summing. Offline provenance is not automatically expanded.',
 'conditional_remainder_before_H_and_Z_bytes':remain,
 'initial_provider_inequality':'P_next + size(H) +16777216+50331648+132759064 <=2147483648; the scalar remainder above leaves H and Z unbound.',
 'future_H_bytes':None,'new_MAT9_bytes':None,'new_review_selection_and_control_bytes':None,
 'future_total_SC_count':None,'future_total_SC_bytes':None,'future_final_U_K_R_bytes':None,
 'raw_and_heap_separation':['The selected canonical peer and root each contribute their bytes once to provider physical P, not once per metadata reference. The held peer artifact is not an additional physical input merely because it produced the canonical copy.','Peer138114/root<=133101 text lengths do not bound their decoded dictionaries, Python object overhead, concurrent serializer strings or lifetime overlap.','Future capture main/loader/bootstrap B, binding, request, MAT9 and result raw buffers require their own exact source/lifetime analysis. No physical-P remainder is a whole-heap or RSS proof.','The initial SC+H inequality remains separate from the final writer U/K/R control union and repeated metadata maps. No historical v10 residual is used as a current final bound.'],
 'new_payload_reads_or_stats':False,'actual_provider_capture_or_proof_jobs':False,'resource_or_absence_observed':False,
 'execution_authorization':False,'runtime_admission':False,'initial_stage_admitted':False,'final_phase_admitted':False,
 'feasibility_or_impossibility_proved':False,'proof_acceptance':False,'full_port_complete':False,
}
raw=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
with (O/'held-peer-accounting-v1.json').open('xb') as f:f.write(raw)
print(json.dumps({'accounting_sha256':sha(raw),'accounting_bytes':len(raw),'held_peer_bytes':len(held),'root_forecast_upper_bytes':rootmax,'conditional_subtotal':subtotal,'conditional_remaining_before_H_Z':remain,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
