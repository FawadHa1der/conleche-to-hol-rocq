"""Seal finite history independent review; no runtime or native input reads."""
import datetime,hashlib,json,stat
from pathlib import Path
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-generation6-preservation-metadata-v1/independent-review')
def raw(p):
 p=Path(p);assert p.is_relative_to('/workspace/conleche-to-hol-rocq/verification/cloud')
 s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1 and p.resolve()==p and 0<s.st_size<=16*2**20
 b=p.read_bytes();assert len(b)==s.st_size;return b
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(x):return(json.dumps(x,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
b=raw(H/'review.json');assert sha(b)=='b5884b59e85e3595a91400723a52604196c78d7467943bdfa5c909268b17bc4d';r=json.loads(b)
assert r['metadata_review_passed']is True and r['blocking_findings']==[]and len(r['checked_files'])==136 and r['check_count']==2268
for p,h in r['checked_files'].items():assert sha(raw(p))==h
tr=json.loads(raw(H/'review-tool-return.json'))['tool_result'];assert tr['chunk_id']=='1fdad1'and tr['exit_code']==0 and 'session_id'not in tr
assert json.loads(tr['output'])['review']=={'path':str(H/'review.json'),'sha256':sha(b)}
pr=json.loads(raw(H/'prior-control-derivation-tool-return.json'))['tool_result'];assert pr['chunk_id']=='d1c58f'and pr['exit_code']==0
files={str(p):sha(raw(p))for p in sorted(H.iterdir())}
manifest={'schema':'persistent_string_promotion_generation6_history_independent_manifest_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'checked_files':files,'file_count':len(files),'checked_source_metadata_inputs':r['checked_files'],'source_metadata_input_count':136,
 'review':{'path':str(H/'review.json'),'sha256':sha(b)},'metadata_review_passed':True,'complete_control_union_accepted':False,'current_process_absence_observed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
m=enc(manifest)
with(H/'manifest.json').open('xb')as f:f.write(m)
freeze={'schema':'persistent_string_promotion_generation6_history_independent_freeze_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'manifest':{'path':str(H/'manifest.json'),'sha256':sha(m)},'review':manifest['review'],'metadata_review_passed':True,'blocking_findings':[],
 'checked_source_metadata_inputs_rehashed':136,'checks':2268,'jobs':8,'leaders':582,'controls':47,'pending_preservation_not_accepted':True,
 'complete_control_union_accepted':False,'current_process_absence_observed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False,'usable_as_origin':False,'whole_failed_generation_archived':False}
f=enc(freeze)
with(H/'freeze.json').open('xb')as stream:stream.write(f)
print(json.dumps({'manifest':freeze['manifest'],'freeze':{'path':str(H/'freeze.json'),'sha256':sha(f)},'review':manifest['review'],'review_source_sha256':files[str(H/'review.py')],'exact_check_return_sha256':files[str(H/'review-tool-return.json')],'file_count':len(files),'metadata_review_passed':True,'full_port_complete':False},sort_keys=True))
