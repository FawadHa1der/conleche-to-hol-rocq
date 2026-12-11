"""Freeze only this supporting static-source review packet."""
import datetime
import hashlib
import json
from pathlib import Path
import stat

H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-final-absence-independent-v5/helper-compatibility')
def raw(path):
    s=path.lstat()
    assert stat.S_ISREG(s.st_mode) and s.st_nlink==1 and 0<s.st_size<=16*2**20
    data=path.read_bytes()
    assert len(data)==s.st_size
    return data
def digest(data):return hashlib.sha256(data).hexdigest()
def encode(value):return (json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
checked={str(H/name):digest(raw(H/name)) for name in ('review.py','review.json','review-tool-collection.json','freeze.py')}
review=json.loads(raw(H/'review.json'))
assert checked[str(H/'review.json')]=='bbe8f48aa652a65130c2c59bbd92b9a83ac39bfc600d9b0586e79d296cf600d7'
assert review['helper_compatibility_passed'] is True and review['blocking_findings']==[]
assert review['check_count']==251 and len(review['checked_files'])==9
for path,sha in review['checked_files'].items():assert digest(raw(Path(path)))==sha
actual=json.loads(raw(H/'review-tool-collection.json'))
assert actual['tool_result']['chunk_id']=='c81680' and actual['tool_result']['exit_code']==0
assert 'session_id' not in actual['tool_result']
printed=json.loads(actual['tool_result']['output'])
assert printed['review']['sha256']==checked[str(H/'review.json')] and printed['check_count']==251
manifest={'schema':'persistent_string_promotion_final_absence_v5_helper_compatibility_manifest_v1',
 'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checked_files':checked,
 'checked_source_dependencies':review['checked_files'],'packet_file_count':4,'source_dependency_count':9,
 'helper_compatibility_passed':True,'process_scan_performed':False,'target_sources_executed':False,
 'proof_acceptance':False,'full_port_complete':False}
data=encode(manifest)
with (H/'manifest.json').open('xb') as f:f.write(data)
manifest_ref={'path':str(H/'manifest.json'),'sha256':digest(data)}
freeze={'schema':'persistent_string_promotion_final_absence_v5_helper_compatibility_freeze_v1',
 'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'manifest':manifest_ref,
 'review':printed['review'],'packet_files_and_nine_source_dependencies_rehashed':True,
 'helper_compatibility_passed':True,'blocking_findings':[],
 'root_final_review_issued':False,'process_scan_performed':False,'target_sources_executed':False,
 'proof_acceptance':False,'full_port_complete':False}
data=encode(freeze)
with (H/'freeze.json').open('xb') as f:f.write(data)
print(json.dumps({'manifest':manifest_ref,'freeze':{'path':str(H/'freeze.json'),'sha256':digest(data)},
 'review':printed['review'],'review_source_sha256':checked[str(H/'review.py')],
 'review_tool_collection_sha256':checked[str(H/'review-tool-collection.json')],
 'helper_compatibility_passed':True,'full_port_complete':False},sort_keys=True))
