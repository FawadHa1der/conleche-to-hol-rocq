"""Root retain advisory width results and arithmetic; no repeat stat or payload check."""
import datetime,hashlib,json,sys
from pathlib import Path,PurePosixPath
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';O=E/'persistent-string-promotion-v13-advisory-identity-width-observation-v1';checked={}
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and not p.is_symlink()and p.is_file()
 b=p.read_bytes();assert len(b)<=32*2**20
 d=hashlib.sha256(b).hexdigest();assert h is None or d==h,(str(p),d,h)
 assert str(p)not in checked or checked[str(p)]==d;checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
def raw_ref(ref):assert set(ref)=={'path','sha256'};return read(ref['path'],ref['sha256'])
def digest(value):return hashlib.sha256((json.dumps(value,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()).hexdigest()
assert sys.flags.isolated and sys.dont_write_bytecode
P=E/'persistent-string-promotion-v13-advisory-width-observation-review-v1'
review=doc(P/'review.json','b513d00b1063c2c1633d50d4c4582eed052bff1f932bcd9d919ba6a88d960653')
assert review['retained_metadata_and_arithmetic_review_passed']is True and review['blocking_findings']==[] and review['check_count']==17338
assert review['source_author_also_this_reviewer']is True and review['independent_implementation_reviewer']=='/root/control_adapters'
for p,h in review['checked_source_and_metadata'].items():read(p,h)
manifest=doc(P/'manifest.json','9f1248f15b7d0a1463efe4e004213e0e8e9064c7083901bc4384045527122008')
for p,h in manifest['files'].items():read(p,h)
doc(P/'freeze.json','b34860bba4324f6209ac2ba774eb72d1a4b4393e7b413d4b2e9f735554739308')
provenance=doc(O/'provenance.json','4c25d3ab4215c6ff4a4677fdfbeda673ab6133bbdd3f19e9cb0a913a246d3c88')
widths=json.loads(raw_ref(provenance['outputs']['identity-widths.json']));lengths=json.loads(raw_ref(provenance['outputs']['serializer-lengths.json']))
declaration=json.loads(raw_ref(provenance['declaration']));pins=declaration['input_refs']
paths=sorted(pins);parents=sorted({str(q)for p in paths for q in PurePosixPath(p).parents})
assert widths['sorted_leaf_paths_sha256']==digest(paths)and widths['sorted_unique_ancestor_paths_sha256']==digest(parents)
assert widths['leaf_count']==len(paths)==15714 and widths['unique_ancestor_count']==len(parents)==1554
assert len(widths['leaf_identity_decimal_widths'])==15714 and len(widths['unique_ancestor_identity_decimal_widths'])==1554
for rows,n in ((widths['leaf_identity_decimal_widths'],9),(widths['unique_ancestor_identity_decimal_widths'],4)):
 for row in rows:assert type(row)is list and len(row)==n and all(type(v)is int and 1<=v<=20 for v in row)
assert lengths['physical_bytes_stat_only']==1879111469
assert lengths['compact_inventory_bytes']==16003938 and lengths['each_compact_jsonl_bytes']==16328537 and lengths['compact_pinmap_bytes']==2883764
five=lengths['compact_inventory_bytes']+2*lengths['each_compact_jsonl_bytes']+2*lengths['compact_pinmap_bytes']
assert five==lengths['five_capture_metadata_bytes_for_observed_widths']==review['five_file_sum']==54428540
assert sum(review['five_distinct_capture_artifact_paths_and_sizes'].values())==five and len(review['five_distinct_capture_artifact_paths_and_sizes'])==5
assert not(set(review['five_distinct_capture_artifact_paths_and_sizes'])&set(pins))
margin=1947615720-1879111469-five;assert margin==lengths['provider_margin_after_only_five_capture_metadata_files_for_observed_widths']==14075711
assert lengths['boundary_capture_shape_for_same_SC_paths_and_observed_widths']==81298956
collection=doc(O/'tool-collection.json','79dcb50ddf87f91916880d52d91674479f45d70fdb8c2ca69f541336daf4ddfa')
assert collection['ordinary_proof_or_archive_job']is False
start=collection['start'];polls=collection['polls'];assert start['tool']=='exec_command'and start['result']['session_id']==2213 and start['result']['chunk_id']=='417047'
assert len(polls)==1 and polls[0]['tool']=='write_stdin'and polls[0]['arguments']['session_id']==2213 and polls[0]['result']['chunk_id']=='4bcc9f'and polls[0]['result']['exit_code']==0
printed=json.loads(polls[0]['result']['output']);assert printed['provenance']['sha256']==checked[str(O/'provenance.json')]and printed['five_capture_metadata_bytes']==five and printed['remaining_before_H_and_other_U_K_R']==margin
assert printed['phase_admitted']is printed['full_port_complete']is False
for rec in (widths,lengths,provenance):assert rec['final_phase_budget_admitted']is rec['proof_acceptance']is rec['full_port_complete']is False
binding_path=E/'persistent-string-promotion-boundary-selection-v10-draft/boundary-bindings.draft.json'
binding=read(binding_path,'7c89eb72c6d14d871fa3756b2d83594adf2ba1f0fa33ee58b042acfafe47721f');assert len(binding)==3124899
read(Path(__file__))
record={'schema':'promotion_v13_advisory_width_root_observation_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'advisory_source_observation_checked':True,'blocking_findings':[],'checked_files':dict(sorted(checked.items())),'retained_metadata_review':{'path':str(P/'review.json'),'sha256':checked[str(P/'review.json')]},'retained_metadata_reviewer_also_source_author':True,'independent_implementation_review':review['independent_source_review'],'actual_advisory_provenance':{'path':str(O/'provenance.json'),'sha256':checked[str(O/'provenance.json')]},'selected_leaves':15714,'unique_ancestors':1554,'physical_bytes_stat_only':1879111469,'five_capture_metadata_bytes_for_observed_widths':five,'remaining_before_H_and_other_U_K_R':margin,'actual_draft_binding_bytes':len(binding),'remaining_after_five_and_binding_before_other_additions':margin-len(binding),'same_SC_boundary_capture_shape_bytes':81298956,'five_file_interpretation':review['five_file_interpretation'],'future_identity_widths_guaranteed':False,'current_payload_hashes_verified':False,'repeat_stat_performed_by_this_review':False,'current_identity_or_absence_accepted':False,'complete_later_U_K_R_counted':False,'final_phase_budget_admitted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'persistent-string-promotion-v13-advisory-width-root-observation-v1.json'
with p.open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'root_observation':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checked_files':len(checked),'five_capture_metadata_bytes':five,'remaining_after_five_and_binding_before_other_additions':margin-len(binding),'full_port_complete':False},sort_keys=True))
