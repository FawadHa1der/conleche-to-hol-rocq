"""Finalize bounded metadata review. Never reopen the oversized original report."""
import datetime,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';A=E/'persistent-string-promotion-boundary-selection-v7-draft';P=E/'persistent-string-promotion-boundary-selection-v7-bounded-projection';H=Path(__file__).parent
ORIGINAL=A/'finite-metadata-closure.json';checked={}
def raw(p,h=None):
 p=Path(p);assert p!=ORIGINAL and p.suffix in ('.json','.py','.md') and p.resolve(strict=True)==p
 s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*2**20
 b=p.read_bytes();a=p.lstat();assert all(getattr(s,k)==getattr(a,k)for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'))
 d=hashlib.sha256(b).hexdigest();assert h is None or h==d,(p,d,h);assert str(p)not in checked or checked[str(p)]==d;checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(raw(p,h))
def encode(d):return (json.dumps(d,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def save(p,d):
 b=encode(d);assert len(b)<=16*2**20;p.open('xb').write(b);return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
labels=doc(H/'label-reconstruction.draft.json','575d727063a6e5f73832732a6bcba7d4fa006e658ea0641a4dc9ff176465251d')
assert labels['label_reconstruction_passed']is True and labels['metadata_review_passed']is False and labels['check_count']==34 and labels['blocking_findings']==[]
for p,h in labels['checked_files'].items():raw(p,h)
history=doc(H/'history-companion-review.json','42c7c20f20072c38b401a0b97591aaed2857d6e87e42994c908b17f4ccc6236b')
assert history['metadata_review_passed']is True and history['complete_leaders']==467 and history['complete_controls']==42 and history['new_receipt_metadata_hashed']==116
for p,h in history['checked_files'].items():raw(p,h)
doc(H/'label-reconstruction-tool-collection.json');doc(H/'history-companion-tool-collection.json')
incident=doc(H/'generated-report-size-incident.json');assert incident['initial_summary_parsed_generated_closure_before_checking_size']is True and incident['selected_payload_read']is False
doc(H/'review-attempt01-tool-collection.json');raw(H/'review_metadata.py')
am=doc(A/'manifest.json','0ba976ba4c6715b784a10bedc901ca42831dce34c6d59f1cb3f57fa6b89a0917');af=doc(A/'selection-freeze.json','22695096b56a23a6839f461cefcbab5b23b2274fb9be1a5ba6e3797de4d22178')
assert am['file_count']==len(am['checked_files'])==28 and len(am['actual_metadata_inputs'])==672
assert all(labels['checked_files'].get(p)==h for p,h in am['actual_metadata_inputs'].items())
for p,h in am['checked_files'].items():
 if p!=str(ORIGINAL):raw(p,h)
assert am['checked_files'][str(ORIGINAL)]=='b3c19514932727a5ebf8c3ffd72d1a66a9877b74b4787a56ffb8c790028988ab'
doc(A/'freeze-tool-collection.json')
index=doc(P/'bounded-closure.json','b07e8f84150a9269c0dae836513d9e32fbc5123ccb52df31a53bfd3f2d131e89')
validation=doc(P/'reconstruction-validation.json','bf3ac183d3ba99aaa0449251e7fbf1510936a55a3ea3dd5b43327574177ca010')
pm=doc(P/'manifest.json','1efc26c7316a7ad0799a015b57d1a2ef498f4711bb8dbb425f79a06dc120d492');pf=doc(P/'projection-freeze.json','e530e9bf127703e932de8835ae69b58a203435f9f9da5d081bcdf836e4c768b9')
assert pm['file_count']==len(pm['checked_files'])==21 and pm['all_checked_files_at_most_16_mib']is True and pm['original_generated_report_excluded_from_checked_files']is True
for p,h in pm['checked_files'].items():raw(p,h)
doc(P/'freeze-tool-collection.json')
assert checked[str(P/'reconstruct.py')]=='04c7c396ed62c735b123cc4206d0d725d1229858c51627620ce5ae93049877dd'
assert pf['manifest']['sha256']==checked[str(P/'manifest.json')]and pf['bounded_index']['sha256']==checked[str(P/'bounded-closure.json')]
assert validation['metadata_read_limit_bytes']==16*2**20 and validation['output_part_limit_bytes']==8*2**20 and validation['metadata_read_count']==672
assert all(checked.get(p)==h for p,h in validation['checked_metadata_and_source_files'].items())
binding=doc(A/'boundary-bindings.draft.json','e1a168fdf3ebc5b3cbcef2b9cf6103eeeca3cee4e3ada103fb4262d92fb0f683')
assert index['binding']==labels['binding']and index['pins']==binding['input_refs']and index['input_count']==len(index['pins'])==7570
assert index['source_freeze_manifest']['sha256']==checked[str(A/'manifest.json')]and index['source']['sha256']==checked[str(A/'assemble.py')]
assert index['original_generated_report']=={'path':str(ORIGINAL),'sha256':am['checked_files'][str(ORIGINAL)],'bytes':18841250}
parts=index['origin_parts'];assert len(parts)==15;origins={};ordered=[];part_sizes=[]
for i,ref in enumerate(parts,1):
 assert set(ref)=={'path','sha256','bytes'} and ref['path']==str(P/('origins-part%03d.json'%i)) and 0<ref['bytes']<=8*2**20
 b=raw(ref['path'],ref['sha256']);assert len(b)==ref['bytes'];part_sizes.append(len(b));part=json.loads(b)
 assert set(part)=={'schema','origins','proof_acceptance','full_port_complete'} and part['schema']=='persistent_string_promotion_selection_v7_origin_part_v1'and part['proof_acceptance']is False and part['full_port_complete']is False
 assert list(part['origins'])==sorted(part['origins'])and len(part['origins'])==(512 if i<15 else 402)
 for p,why in part['origins'].items():
  assert p not in origins and type(why)is list and why and all(type(w)is str for w in why);origins[p]=why;ordered.append(p)
assert ordered==sorted(ordered)and set(origins)==set(binding['input_refs'])and len(origins)==index['origin_entry_count']==7570
assert max(part_sizes)==validation['largest_part_bytes']==1402939
whole={'pins':index['pins'],'origins':origins,'historical_pair_redirects':index['historical_pair_redirects'],'historical_lexical_alias_declarations':index['historical_lexical_alias_declarations'],'opaque_archive_inventories':index['opaque_archive_inventories'],'proof_acceptance':False,'full_port_complete':False}
b=encode(whole);digest=hashlib.sha256(b).hexdigest();assert len(b)==18841250 and digest==am['checked_files'][str(ORIGINAL)]==index['exact_original_pretty_encoding_sha256_reconstructed_from_bounded_metadata']==validation['source_report_reconstructed_sha256']
assert len(index['historical_pair_redirects'])==23 and len(index['historical_lexical_alias_declarations'])==2 and len(set(index['opaque_archive_inventories']))==14
for d in (index,validation,pf):assert d['proof_acceptance']is False and d['full_port_complete']is False and d['actual_prepare_executed']is False
assert index['original_current_file_bytes_rehashed_by_reconstruction']is False and index['oversized_original_report_opened_by_reconstruction']is False
assert str(ORIGINAL)not in checked
raw(Path(__file__))
detail={'schema':'persistent_string_promotion_selection_v7_independent_final_metadata_details_v1','reviewer':'history_union_peer','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'metadata_review_passed':True,'blocking_findings':[],'checked_files':checked,'binding':labels['binding'],'label_reconstruction':{'path':str(H/'label-reconstruction.draft.json'),'sha256':checked[str(H/'label-reconstruction.draft.json')]},'history_companion_review':{'path':str(H/'history-companion-review.json'),'sha256':checked[str(H/'history-companion-review.json')]},'bounded_closure':{'path':str(P/'bounded-closure.json'),'sha256':checked[str(P/'bounded-closure.json')]},'projection_freeze':{'path':str(P/'projection-freeze.json'),'sha256':checked[str(P/'projection-freeze.json')]},'source_freeze':{'path':str(A/'selection-freeze.json'),'sha256':checked[str(A/'selection-freeze.json')]},'initial_generated_report_probe_incident':{'path':str(H/'generated-report-size-incident.json'),'sha256':checked[str(H/'generated-report-size-incident.json')]},'independently_reconstructed_input_count':7570,'independently_reconstructed_metadata_read_domain':672,'complete_origin_entries_from_bounded_parts':7570,'bounded_origin_part_count':15,'largest_origin_part_bytes':max(part_sizes),'reconstructed_original_report_sha256':digest,'reconstructed_original_report_bytes':len(b),'oversized_original_report_excluded_from_current_checked_files':True,'oversized_original_current_file_hash_rechecked':False,'initial_preliminary_probe_parsed_oversized_generated_metadata':True,'metadata_identity_stats_performed':True,'fresh_full_selected_leaf_census_performed':False,'selected_payload_hashes_verified':False,'actual_prepare_executed':False,'current_absence_observed':False,'proof_acceptance':False,'full_port_complete':False,'scope':'Independent exact7570-label/672-metadata reachable closure, retained stat declarations, seven-job467-leader42-control history and final source clearances. Fifteen bounded origin parts reconstruct the frozen generated report digest in memory. Initial preliminary over-cap generated-metadata probe and dedicated refusal retained; no current oversized-original rehash is claimed. No proof/archive/binary payload read, full selected-leaf census, process scan or prepare.'}
dref=save(H/'final-review-details.json',detail)
checked_with_details=dict(checked);checked_with_details[dref['path']]=dref['sha256']
record={'schema':'persistent_string_promotion_boundary_selection_independent_review_v7','reviewer':'history_union_peer','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'metadata_review_passed':True,'blocking_findings':[],'checked_files':checked_with_details,'checked_files_scope':'Only current independently hashed bounded metadata and source files. Selected proof/archive/binary payloads and oversized original generated report are excluded. Prior over-cap generated-metadata probe is explicitly retained in details.','binding':labels['binding'],'details':dref,'input_count':7570,'total_stat_bytes':1638318523,'leaders':467,'controls':42,'jobs':7,'new_receipts':116,'history_order_corrected':True,'actual_prepare_executed':False,'payload_hashes_or_current_absence_verified':False,'proof_acceptance':False,'full_port_complete':False}
ref=save(C/'persistent-string-promotion-boundary-selection-independent-review-v7.json',record)
print(json.dumps({'review':ref,'details':dref,'checked_files':len(checked_with_details),'metadata_review_passed':True,'input_count':7570,'total_stat_bytes':1638318523,'oversized_original_current_file_hash_rechecked':False,'actual_prepare_executed':False,'full_port_complete':False},sort_keys=True))
