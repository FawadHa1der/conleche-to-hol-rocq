"""Freeze concrete source artifacts and explicit source context, not runtime inputs."""
import datetime,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=Path(__file__).parent
FALSE={'execution_authorization':False,'compiler_launch_authorized':False,'actual_capture_executed':False,'actual_prepare_executed':False,'actual_acceptance_executed':False,'current_process_absence_observed':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
def read(p):
 s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*2**20 and p.resolve()==p
 b=p.read_bytes();t=p.lstat();assert tuple(getattr(s,k)for k in ('st_dev','st_ino','st_size','st_mtime_ns','st_ctime_ns'))==tuple(getattr(t,k)for k in ('st_dev','st_ino','st_size','st_mtime_ns','st_ctime_ns'))
 return b
def ref(p,h=None):
 b=read(p);d=hashlib.sha256(b).hexdigest();assert h is None or h==d;return {'path':str(p),'sha256':d}
def save(p,v):
 b=(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode();assert len(b)<=16*2**20
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
p=json.loads(read(H/'PARAMETERS.resolved.json'));gen=json.loads(read(H/'source-generation.json'));accept=json.loads(read(H/'acceptance/source-generation.json'))
assert gen['source']==ref(H/'prepare.py','ffc406b39946977a52a1b3e370bee871b35c5074d588979a54d1e683b3a73f15')
assert accept['candidate']==ref(H/'acceptance/confirm-preparation.candidate.py','893755baaf13201d03f4cf7f902e4bb3447304683a4ebe7625507cd2ba08a494')
assert gen['expected_input_count']==p['expected_input_count']==13200 and gen['expected_input_bytes']==p['expected_input_bytes']==1930776005
component=ref(E/'persistent-string-promotion-capture-v8-component-root-review-v1/review.json','6b73b3fc9d64015bfd32b7aba4f11f4b3a04077a882e012e52c28d6e005e5306')
issuer=ref(E/'persistent-string-promotion-boundary-preparation-root-launch-v9/issue-request.py','5bc926feb64d76445a38d0082517018ef13667e0954d19d78ef9580e2f17be34');derivation=ref(Path(issuer['path']).parent/'issue-source-derivation.json')
context={'schema':'persistent_string_promotion_capture_v8_concrete_source_context_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_generation':ref(H/'source-generation.json'),'acceptance_source_generation':ref(H/'acceptance/source-generation.json'),'component_root_review':component,'concrete_parameters':ref(H/'PARAMETERS.resolved.json'),'acceptance_parameters':ref(H/'acceptance/PARAMETERS.resolved.json'),'binding':p['binding'],'selected_history':p['selected_history'],'selection_root_review':p['selection_root_review'],'selection_peer_review':p['selection_peer_review'],'materializer':p['materializer'],'materializer_root_review':p['materializer_root_review'],'request_issuer':issuer,'request_issuer_derivation':derivation,'expected_input_count':13200,'expected_input_bytes':1930776005,'job_count':11,'leader_count':585,'control_count':59,'positive_sessions':p['post_disposition_sessions'],'historical_scaffold_contract_unchanged':True,'historical_scaffold_scope_document':'CONTRACT.md describes the earlier parameterized stage; this context records the later concrete source generation. No earlier artifact was rewritten.','final_source_descriptors_concrete':True,'future_actual_request_collection_outcome_remain_unissued':True,'selected_payload_bytes_opened':False,**FALSE}
cref=save(H/'concrete-source-context.json',context)
paths=sorted(p for p in H.rglob('*')if p.is_file()and p.name not in ('manifest.json','freeze.json','freeze-tool-return.json'))
files={str(p):ref(p)['sha256']for p in paths};files.update({r['path']:r['sha256']for r in (component,issuer,derivation)})
manifest=save(H/'manifest.json',{'schema':'persistent_string_promotion_boundary_preparation_source_manifest_v8','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'files':files,'file_count':len(files),'context':cref,'source':gen['source'],'acceptance_helper':accept['candidate'],**FALSE})
freeze=save(H/'freeze.json',{'schema':'persistent_string_promotion_boundary_preparation_source_freeze_v8','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'manifest':manifest,'source':gen['source'],'acceptance_helper':accept['candidate'],'file_count':len(files),'independent_final_source_review_pending':True,**FALSE})
print(json.dumps({'manifest':manifest,'freeze':freeze,'context':cref,'files':len(files),'source':gen['source'],'acceptance_helper':accept['candidate'],'request_issuer':issuer,**FALSE},sort_keys=True))
