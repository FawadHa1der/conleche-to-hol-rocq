"""Join scoped static source demands without claiming full runtime closure."""
from pathlib import Path
import json,hashlib,sys
R=Path('/workspace/conleche-to-hol-rocq');O=Path(__file__).parent
checked={};sizes={};union={}
def read(p,h=None):
 p=Path(p);assert p.is_file()and not p.is_symlink();b=p.read_bytes();z=hashlib.sha256(b).hexdigest();assert len(b)<=16*2**20 and(h is None or h==z)
 assert str(p)not in checked or checked[str(p)]==z;checked[str(p)]=z;sizes[str(p)]=len(b);return b
def doc(p,h=None):return json.loads(read(p,h))
def save(p,j):
 raw=(json.dumps(j,indent=2,sort_keys=True)+'\n').encode()
 with p.open('xb')as f:f.write(raw)
 return {'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()}
assert sys.flags.isolated and sys.dont_write_bytecode
specs=[('direct-layer/report-v2.json','215c50cb77a89b3f215e4f3212739fec6a161f717338ce946f855a15bff4d6ce','required_direct_refs',724),('recursive-core/report.json','84e95e122b7cc7229b3e63e44f7de81d086f7a3e10b89d2f31ef0e2ff8ecd215','required_physical_refs',735),('mat-fixed/report.json','c3dc11eef4de7eb8db6adeed016c20e36f3636b7b1510cba308a9a1c7eaf26f1','required_physical_refs',1331),('remaining-stage-direct-scan.json','b6b20855d8d5972c954b92cce7294500ed90b14bda2c00598891dfa7e9f03241','required_physical_refs',1700)]
for name,h,key,count in specs:
 j=doc(O/name,h);assert j['proof_acceptance']is j['full_port_complete']is False;assert len(j[key])==count
 for p,z in j['checked_source_metadata'].items():read(p,z)
 for p,z in j[key].items():assert p not in union or union[p]==z;union[p]=z
cause=doc(O/'root-cause.json','1b83a4be4d0605c66a35fdaf6b34d1a9a7d614b26e13a224cbb334016fd783f9')
for p,z in cause['checked_files'].items():read(p,z)
binding=doc(cause['source_metadata_refs']['failed_binding']['path'],cause['source_metadata_refs']['failed_binding']['sha256']);pins=binding['input_refs']
missing={p:z for p,z in union.items()if p not in pins};conflict={p:z for p,z in union.items()if p in pins and pins[p]!=z}
assert missing==cause['minimum_direct_edge_addition']and len(missing)==1 and conflict=={}
for p,z in missing.items():assert len(read(p,z))==937
child=doc(O/'static-reader-child-manifest.json','72f7e4d073cab88b1e186c86ca35c1e1d457c3599534bda86c5c3ad826fbc6a7')
for p,z in child['files'].items():read(p,z)
for p in O.rglob('*'):
 if p.is_file():read(p)
summary={'schema':'promotion_v13_failed_capture_finite_missing_edge_proposal_v1','reviewer':'/root/boundary_wrapper_recovery','failed_binding':cause['source_metadata_refs']['failed_binding'],'root_cause':{'path':str(O/'root-cause.json'),'sha256':checked[str(O/'root-cause.json')]},'scoped_reports':[{'path':str(O/n),'sha256':h,'required_refs':count}for n,h,key,count in specs],'distinct_union_required_refs':len(union),'union_selected_exact':len(union)-1,'union_missing':missing,'union_conflicting':conflict,'minimum_required_addition_bytes':937,'root_cause_summary':cause['root_cause'],'fresh_generation_and_reviewed_explicit_closure_required':True,'failed_selection_and_capture_preserved_unchanged':True,'all_arbitrary_nested_descriptor_expansion_rejected':True,'provider_logical_whole_not_added_as_physical':True,'additional_known_missing_edge_found_in_scoped_static_scans':False,'not_a_full_dynamic_closure_proof':True,'remaining_unproven_scope':['original legacy verify_recipe and separate V11/V12 static-provenance bodies','legacy predecessors and observed-input closure internals','guard validate_recovery whole-map and fixed-post-replay internals','diagnostic/G5/G6/G7 adapters and receipt-input replay','preserved_archive_job and portable_decoder_job internals','provider archive/member/logical obligations'],'actual_provider_or_consumer_execution':False,'physical_payload_reread':False,'new_generation_admitted':False,'proof_acceptance':False,'full_port_complete':False}
summary_ref=save(O/'finite-proposal.json',summary)
read(O/'finite-proposal.json',summary_ref['sha256'])
manifest=save(O/'manifest.json',{'schema':'promotion_v13_closure_diagnosis_manifest_v1','files':dict(sorted(checked.items())),'file_count':len(checked),'source_metadata_bytes':sum(sizes.values()),'proof_acceptance':False,'full_port_complete':False})
freeze=save(O/'freeze.json',{'schema':'promotion_v13_closure_diagnosis_freeze_v1','finite_proposal':summary_ref,'manifest':manifest,'minimum_required_addition_bytes':937,'missing_edges':1,'conflicting_edges':0,'complete_dynamic_closure_proved':False,'failed_artifacts_modified':False,'proof_acceptance':False,'full_port_complete':False})
paths=sorted({str(p.relative_to(R))for p in O.rglob('*')if p.is_file()}|{str((O/'commit-allowlist.txt').relative_to(R))})
with(O/'commit-allowlist.txt').open('x')as f:f.write('\n'.join(paths)+'\n')
print(json.dumps({'proposal':summary_ref,'manifest':manifest,'freeze':freeze,'union_refs':len(union),'metadata_files_rehashed':len(checked),'finite_commit_paths':len(paths),'missing_bytes':937},sort_keys=True))
