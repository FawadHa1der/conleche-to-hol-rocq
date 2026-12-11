"""Freeze finite supporting source-only conservation review and exact returns."""
import datetime,hashlib,json,stat
from pathlib import Path
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-final-absence-launch-independent-v6/helper-conservation')
def raw(p):
 s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1 and p.resolve()==p and 0<s.st_size<=16*2**20
 b=p.read_bytes();assert len(b)==s.st_size;return b
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(x):return(json.dumps(x,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
b=raw(H/'review.json');assert sha(b)=='51321c48d7ebb8a6d397a7de8388830ccc9a88aec5d302a1a413399b4b14ec94';review=json.loads(b)
assert review['helper_conservation_review_passed']is True and review['blocking_findings']==[]and review['check_count']==202 and review['helper_definition_count']==6
assert len(review['checked_files'])==21 and len(review['full11_selected_definition_sha256'])==8
for p,h in review['checked_files'].items():assert sha(raw(Path(p)))==h
actual=json.loads(raw(H/'review-attempt02-tool-collection.json'));tr=actual['tool_result']
assert tr['chunk_id']=='52f335'and tr['exit_code']==0 and 'session_id'not in tr
assert json.loads(tr['output'])['review']=={'path':str(H/'review.json'),'sha256':sha(b)}
files={str(p):sha(raw(p))for p in sorted(H.iterdir())}
manifest={'schema':'persistent_string_promotion_final_absence_launch_v6_helper_conservation_manifest_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'checked_files':files,'file_count':len(files),'checked_source_and_control_inputs':review['checked_files'],'source_and_control_input_count':21,
 'review':{'path':str(H/'review.json'),'sha256':sha(b)},'supporting_review_only':True,'helper_conservation_review_passed':True,
 'actual_scan_or_activation':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
m=enc(manifest)
with(H/'manifest.json').open('xb')as f:f.write(m)
freeze={'schema':'persistent_string_promotion_final_absence_launch_v6_helper_conservation_freeze_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'manifest':{'path':str(H/'manifest.json'),'sha256':sha(m)},'review':manifest['review'],'helper_conservation_review_passed':True,'blocking_findings':[],
 'source_check_count':202,'helper_definition_count':6,'source_and_control_input_count':21,'all_source_and_control_inputs_rehashed':True,
 'supporting_review_only':True,'C_envelope_issued':False,'target_code_executed':False,'generator_executed':False,'issuer_executed':False,'confirmer_executed':False,'collector_executed':False,
 'actual_scan_or_activation':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
f=enc(freeze)
with(H/'freeze.json').open('xb')as stream:stream.write(f)
print(json.dumps({'manifest':freeze['manifest'],'freeze':{'path':str(H/'freeze.json'),'sha256':sha(f)},'review':manifest['review'],'source':{'path':str(H/'review_final_v2.py'),'sha256':files[str(H/'review_final_v2.py')]},'review_tool_collection':{'path':str(H/'review-attempt02-tool-collection.json'),'sha256':files[str(H/'review-attempt02-tool-collection.json')]},'file_count':len(files),'helper_conservation_review_passed':True,'full_port_complete':False},sort_keys=True))
