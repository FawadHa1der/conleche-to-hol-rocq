#!/usr/bin/env python3
"""Algebraic compact-root size forecast, without constructing a root record."""
from pathlib import Path
import ast,hashlib,json,re
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
O=E/'persistent-string-promotion-v13-g7-coherent-route-phase-analysis-v2/compact-root-addendum-v1'
anchors={
 'recipe':(E/'persistent-string-promotion-v13-g7-coherent-route-source-v2/independent-v1/combined-runtime-component-recipe-v2.json','d51de2af17eb9a62bddbf4f1fafdf34000a73ba18f1d9bc03d8aac2acac17d4d'),
 'audit':(E/'persistent-string-promotion-v13-combined-map-sufficiency-source-audit-v1/review.json','6766757f8285a1826653c50490bf70303af98db76796656009dc1b1a709648d4'),
 'placement':(E/'persistent-string-promotion-v13-g7-coherent-route-root-v1/generation.json','b9db2f3829c68602b3b97d4b02b131392dadbaadedbeb57ca334917fa1316a98'),
 'source_API_root':(C/'persistent-string-promotion-v13-g7-coherent-route-builder-root-source-review-v1.json','f8af40445fcffc6d04e186ffc353845fe763e67b6beeeaf09f6e7ab25680188d'),
 'declaration':(E/'persistent-string-promotion-boundary-selection-v11-draft/source-resolution-observation-v1/declaration.json','3b38cf56142243822c0c69c8bcf7fc1a60e842eaa32f983c32b208f4d22e8447'),
 'phase':(E/'persistent-string-promotion-v13-g7-coherent-route-phase-analysis-v1/analysis-v1.json','cff626771a791b5e9c63ac57e503f776b504d3c1943dcb9698c3a546ffd1d20f'),
 'MAT8':(E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py','5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71'),
}
def sha(raw):return hashlib.sha256(raw).hexdigest()
raws={};pins={}
for name,(path,h) in anchors.items():
 raw=path.read_bytes();assert sha(raw)==h,str(path)
 raws[name]=raw;pins[str(path)]={'sha256':h,'bytes':len(raw)}
j={name:json.loads(raw) for name,raw in raws.items() if anchors[name][0].suffix=='.json'}
recipe=j['recipe'];known=recipe['component_resolved_content_pin_predictions'];pending=recipe['pending_descriptors']
assert len(known)==900 and len(pending)==1 and pending[0]['sha256'] is None
peer_path=pending[0]['path'];root_path=str(C/'persistent-string-promotion-recovery-root-source-review-v14.json')
assert peer_path==str(C/'persistent-string-promotion-recovery-independent-source-review-v14.json')
assert peer_path not in known and root_path not in known
assert all(p.isascii() and re.fullmatch('[0-9a-f]{64}',h) for p,h in known.items())
audit=j['audit'];assert audit['audit_passed'] is True and audit['blocking_findings']==[] and audit['conditional_combined_map_count']==901
assert audit['future_peer_hash'] is None and audit['fresh_combined_source_review_issued'] is False
placement=j['placement'];assert placement['actual_source_files_written']==4 and placement['actual_source_bytes_written']==751528
assert placement['builder_root_source_review']['sha256']==anchors['source_API_root'][1]
assert all(known.get(p)==v['sha256'] for p,v in placement['actual_outputs'].items())
assert sum(v['bytes'] for v in placement['actual_outputs'].values())==751528
oldSC=j['declaration']['input_refs'];assert len(oldSC)==15721
assert not (set(placement['actual_outputs'])|{root_path,peer_path}) & set(oldSC)
ast.parse(raws['MAT8'])
fields='schema issuer recorded_utc source_review_passed blocking_findings checked_files independent_source_review execution_authorization proof_acceptance full_port_complete'.split()
assert len(fields)==10 and "exact(root,'"+' '.join(fields)+"'" in raws['MAT8'].decode()
def quoted(value):
 return len(json.dumps(value,ensure_ascii=True,sort_keys=True,separators=(',',':'),allow_nan=False).encode('utf-8'))
paths=list(known)+[peer_path];assert len(set(paths))==901
path_quoted_sum=sum(quoted(p) for p in paths)
map_bytes=2+900+path_quoted_sum+901*(1+66)
peer_descriptor_bytes=2+1+quoted('path')+1+quoted(peer_path)+quoted('sha256')+1+66
values={
 'schema':quoted('persistent_string_promotion_recovery_root_source_review_v13'),
 'issuer':quoted('root'),'recorded_utc':34,'source_review_passed':4,'blocking_findings':2,
 'checked_files':map_bytes,'independent_source_review':peer_descriptor_bytes,
 'execution_authorization':5,'proof_acceptance':5,'full_port_complete':5,
}
assert set(values)==set(fields)
root_max=2+9+sum(quoted(k)+1+v for k,v in values.items())+1
assert (path_quoted_sum,map_bytes,peer_descriptor_bytes,root_max)==(71303,132572,209,133101)
source_floor=j['phase']['retained_SC_premise']['bytes']+751528
assert source_floor==1879911797
report={
 'schema':'promotion_v13_compact_combined_root_algebraic_forecast_v1',
 'checked_source_metadata':pins,'source_metadata_analysis_passed':True,
 'encoder_contract':{'ensure_ascii':True,'sort_keys':True,'separators':[',',':'],'allow_nan':False,'trailing_newline_bytes':1},
 'root_field_count':10,'root_fields':fields,'root_schema':'persistent_string_promotion_recovery_root_source_review_v13',
 'root_target_path':root_path,'pending_peer_path':peer_path,'actual_future_peer_sha256':None,
 'known_source_pin_count':900,'conditional_checked_files_count':901,
 'future_peer_hash_constraints':'64 lowercase hexadecimal ASCII characters; used twice, without inventing a digest.',
 'future_UTC_constraints':'Root confirmed datetime.now(UTC).isoformat(timespec=microseconds):32 ASCII characters with no JSON escapes. Under any shorter <=32 unescaped ISO-UTC string the same figure is an upper bound.',
 'quoted_path_bytes_sum':path_quoted_sum,'checked_map_compact_bytes':map_bytes,
 'independent_peer_descriptor_compact_bytes':peer_descriptor_bytes,'other_root_shell_including_newline_bytes':root_max-map_bytes-peer_descriptor_bytes,
 'field_value_encoded_lengths':values,'conditional_root_encoded_upper_bytes':root_max,
 'conditional_exact_length_for_confirmed_microsecond_UTC':root_max,
 'actual_root_record_generated':False,'actual_root_record_sha256':None,'actual_recorded_utc':None,
 'actual_placed_four_source_bytes':751528,'source_floor_before_peer_root_MAT_and_other_controls':source_floor,
 'distinct_new_peer_and_root_paths_not_in_original_SC':True,
 'physical_equation':'P_next = 1879911797 + size(actual_peer) + size(actual_root) + Z; Z is the exact disjoint union of newly required MAT9/source-review/selection/control physical inputs, not arbitrary offline audit ancestry.',
 'root_term_condition':'size(actual_root)<=133101 only if the reviewed exact901 map, closed10 schema and confirmed encoder/UTC constraints are preserved; no actual root exists in this forecast.',
 'conditional_provider_remainder_equation_before_H_and_Z':'1947615720 - 1879911797 - size(actual_peer) - size(actual_root)',
 'using_root_upper_bound_remainder_before_peer_H_Z':1947615720-source_floor-root_max,
 'actual_peer_bytes':None,'new_MAT9_bytes':None,'additional_new_control_bytes':None,'future_H_bytes':None,
 'separate_live_allocation_obligations':['Provider P counts each selected physical leaf once. The new peer/root raw bytes join that physical map if selected by the actual reader authority.','Decoded root/peer dictionaries and serializer temporary strings are additional live allocations, not bounded by the compact byte totals.','Capture bootstrap/main B includes its actual capture/MAT/binding/request buffers; new sizes and overlap must be derived from the eventual source.','Initial SC+H phase remains distinct from final U/K/R, whose complete accepted control set, map repetition and actual widths remain unresolved.','Resource headroom and disk samples are separate from the fixed2GiB provider cap; no fresh resource or absence observation occurs here.'],
 'new_materializer_or_runtime_source_executed':False,'payload_reads_or_stats':False,'actual_jobs_run':False,
 'complete_future_U_K_R_bound':False,'initial_stage_admitted':False,'final_phase_admitted':False,
 'feasibility_or_impossibility_proved':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,
}
raw=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
with (O/'forecast-v1.json').open('xb') as f:f.write(raw)
print(json.dumps({'forecast_sha256':sha(raw),'forecast_bytes':len(raw),'checked_metadata_pins':len(pins),'root_encoded_upper':root_max,'map_bytes':map_bytes,'peer_descriptor_bytes':peer_descriptor_bytes,'shell_bytes':root_max-map_bytes-peer_descriptor_bytes,'actual_peer_bytes':None,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
