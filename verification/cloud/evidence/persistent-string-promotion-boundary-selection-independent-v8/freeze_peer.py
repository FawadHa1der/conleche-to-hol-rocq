"""Freeze completed independent V8 metadata packet; no selected input reread/census."""
import datetime,hashlib,json,stat
from pathlib import Path
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-independent-v8')
C=H.parents[1];FINAL=C/'persistent-string-promotion-boundary-selection-independent-review-v8.json'
def raw(p):
 s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1 and p.resolve()==p and 0<s.st_size<=16*2**20
 b=p.read_bytes();assert len(b)==s.st_size;return b
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(x):return(json.dumps(x,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
b=raw(FINAL);assert sha(b)=='03a151d9dbd908a5165b54b1f8e381919c4b8d6c83f1f5af198bafe19eeecd4f';review=json.loads(b)
assert review['metadata_review_passed']is True and review['blocking_findings']==[] and len(review['checked_files'])==862
actual=json.loads(raw(H/'finalize-attempt02-tool-collection.json'));tr=actual['tool_result']
assert tr['chunk_id']=='6aefaf'and tr['exit_code']==0 and 'session_id'not in tr
assert json.loads(tr['output'])['review']=={'path':str(FINAL),'sha256':sha(b)}
files={str(p):sha(raw(p))for p in sorted(H.iterdir())}
files[str(FINAL)]=sha(b)
manifest={'schema':'persistent_string_promotion_selection_v8_independent_metadata_manifest_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'checked_files':files,'file_count':len(files),'final_review':{'path':str(FINAL),'sha256':sha(b)},'final_review_checked_source_metadata_files':862,
 'full_review_inputs_rehashed_by_freeze':False,'scope':'Freeze of owned source/review/tool-return packet and immutable final envelope; full bounded inputs already rehashed by finalizer.',
 'metadata_review_passed':True,'selected_payload_contents_read':False,'full_selected_leaf_census_performed':False,'actual_prepare_executed':False,'proof_acceptance':False,'full_port_complete':False}
m=enc(manifest)
with(H/'manifest.json').open('xb')as f:f.write(m)
freeze={'schema':'persistent_string_promotion_selection_v8_independent_metadata_freeze_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'manifest':{'path':str(H/'manifest.json'),'sha256':sha(m)},'review':manifest['final_review'],'metadata_review_passed':True,'blocking_findings':[],
 'input_count':7719,'original_input_count':7570,'added_count':149,'total_stat_bytes_declared':1666193488,'ordinary_jobs':7,'leaders':467,'controls':42,
 'selected_payload_contents_read':False,'full_selected_leaf_census_performed':False,'actual_prepare_executed':False,'current_process_absence_observed':False,'compiler_launch_authorized':False,'gate_issued':False,'proof_acceptance':False,'full_port_complete':False}
f=enc(freeze)
with(H/'freeze.json').open('xb')as stream:stream.write(f)
print(json.dumps({'manifest':freeze['manifest'],'freeze':{'path':str(H/'freeze.json'),'sha256':sha(f)},'review':manifest['final_review'],'packet_files':len(files),'metadata_review_passed':True,'full_port_complete':False},sort_keys=True))
