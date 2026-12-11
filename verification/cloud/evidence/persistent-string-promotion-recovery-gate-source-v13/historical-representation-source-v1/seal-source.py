"""Exclusive bounded source/metadata sealing. No archive/native input access."""
import hashlib,json
from pathlib import Path
H=Path(__file__).parent;P=H.parent
def sha(raw):return hashlib.sha256(raw).hexdigest()
def pin(path):
 path=Path(path);assert path.is_file()and not path.is_symlink()and path.stat().st_size<=16*2**20
 raw=path.read_bytes();return str(path),sha(raw),len(raw)
def write(name,value):
 path=H/name;raw=(json.dumps(value,indent=2,sort_keys=True)+'\n').encode()
 with path.open('xb')as f:f.write(raw)
 return {'path':str(path),'sha256':sha(raw)}
selected=[H/name for name in ('provider.draft09.py','fixed-policy-v4.json','API-v3.md','test-provider-v7.py','test-provider-v2.py','provider-draft09-fixtures.json','check-final-metadata-sizing-v2.py','final-metadata-sizing-v2.json','seal-source.py')]
selected += [H/'stream-verifier'/name for name in ('stream_verifier.py','manifest.json','freeze.json')]
selected += [P/'hol-callsite-authority-v1/helper-hol-authorities.json',P/'mat-hol-authority-census-v1/census.json']
# Complete exact execution wrappers are retained, including failed author calls.
selected += sorted((H/'dispatch-v1').glob('*.json'))+sorted((H/'dispatch-v2').glob('*.json'))
rows=[pin(p)for p in selected];files={p:h for p,h,n in rows};assert len(files)==len(rows)
assert files[str(H/'provider.draft09.py')]=='b55630fa703309092b4cbbbf21e90287d89aca7ac570bfb652ac7fe0e5095ce3'
assert files[str(H/'fixed-policy-v4.json')]=='de41922a25350051238bf6a196da734f0f357e28d9cc8497442f0bb1d24b4d43'
tests=json.loads((H/'provider-draft09-fixtures.json').read_bytes());assert tests['checks_passed']==160 and tests['actual_archive_part_native_payload_read']is False
history={};sizes={}
for path in sorted(H.rglob('*')):
 if path.is_file():
  p,h,n=pin(path);history[p]=h;sizes[p]=n
historical=write('historical-authoring-ledger.json',{'schema':'promotion_v13_historical_representation_authoring_ledger_v1','scope':'preserved_authoring_versions_and_exact_returns_not_an_automatic_runtime_input_map','historical_files':history,'bytes':sum(sizes.values()),'discarded_versions_overwritten':False,'runtime_closure_authority':False,'proof_acceptance':False,'full_port_complete':False})
report=write('source-report.json',{'schema':'promotion_v13_historical_representation_author_source_report_v1','status':'held_source_candidate_pending_independent_and_root_clearance','author_source_checks_passed':True,'selected_source':{'path':str(H/'provider.draft09.py'),'sha256':files[str(H/'provider.draft09.py')]},'fixed_policy':{'path':str(H/'fixed-policy-v4.json'),'sha256':files[str(H/'fixed-policy-v4.json')]},'stream_verifier':{'path':str(H/'stream-verifier/stream_verifier.py'),'sha256':files[str(H/'stream-verifier/stream_verifier.py')]},'checked_source_metadata':files,'final_owned_tiny_checks':160,'historical_authoring_ledger':historical,'fixed_source_map_equality_precedes_untrusted_map_encoding':True,'two_closed_whole_map_authorities_only':True,'whole_raw_only_in_fixed_post_replay':True,'same_owner_phase_continuation_required':True,'poison_retains_traceback_alias_bytes_and_charge':True,'finite_returned_metadata_remains_charged':True,'caps':{'files':16384,'leaf_bytes':268435456,'aggregate_bytes':2147483648,'permanent_index_bytes':16777216,'work_bytes':50331648},'root_prepared_context_reference_overhead_external_bytes':1179744,'metadata_sizing_is_not_actual_peak_observation':True,'final_physical_feasibility_established':False,'actual_archive_part_or_native_payloads_read':False,'actual_provider_factories_or_post_replay_executed':False,'independent_source_review_passed':False,'root_source_review_passed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
for ref in (historical,report):
 p,h,n=pin(ref['path']);files[p]=h;rows.append((p,h,n))
manifest=write('source-manifest.json',{'schema':'promotion_v13_historical_representation_selected_source_manifest_v1','files':dict(sorted(files.items())),'file_count':len(files),'total_bytes':sum(n for p,h,n in rows),'historical_ledger_is_provenance_not_recursive_runtime_authority':True,'actual_payload_reads':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=write('source-freeze.json',{'schema':'promotion_v13_historical_representation_selected_source_freeze_v1','manifest':manifest,'source_report':report,'selected_source':{'path':str(H/'provider.draft09.py'),'sha256':files[str(H/'provider.draft09.py')]},'fixed_policy':{'path':str(H/'fixed-policy-v4.json'),'sha256':files[str(H/'fixed-policy-v4.json')]},'all_selected_files_immutable':True,'source_only':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':manifest,'freeze':freeze,'report':report,'historical_ledger':historical,'file_count':len(files),'bytes':sum(n for p,h,n in rows),'full_port_complete':False},sort_keys=True))
