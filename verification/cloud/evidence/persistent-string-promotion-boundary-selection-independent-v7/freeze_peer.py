"""Freeze finite peer control packet and the unchanged final envelope."""
import hashlib,json,stat
from pathlib import Path
H=Path(__file__).parent;C=H.parents[1];review=C/'persistent-string-promotion-boundary-selection-independent-review-v7.json';checked={}
def read(p,h=None):
 s=p.lstat();assert p.suffix in ('.py','.json')and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*2**20
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or h==d;checked[str(p)]=d;return b
def save(p,d):
 b=(json.dumps(d,indent=2,sort_keys=True)+'\n').encode();p.open('xb').write(b);return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
record=json.loads(read(review,'b4b87e83dd26201a9ede335be988e165ec2721c031dbc48a7d057fa4c1509f43'))
assert record['metadata_review_passed']is True and record['blocking_findings']==[] and len(record['checked_files'])==737
for p in sorted(H.iterdir()):
 assert p.is_file();read(p)
actual=json.loads(read(H/'finalize-attempt02-tool-collection.json'));assert actual['tool_result']['chunk_id']=='a9c831'and actual['tool_result']['exit_code']==0 and 'session_id'not in actual['tool_result']
out=json.loads(actual['tool_result']['output']);assert out['review']['sha256']==checked[str(review)]and out['checked_files']==737
manifest=save(H/'manifest.json',{'schema':'persistent_string_promotion_selection_v7_independent_metadata_review_manifest_v1','checked_files':checked,'file_count':len(checked),'final_review':{'path':str(review),'sha256':checked[str(review)]},'full_review_current_input_pin_count':737,'full_review_inputs_rehashed_by_freeze':False,'scope':'Freeze of finite peer control packet and unchanged final envelope. The finalizer separately hashed its737 current metadata/source inputs; those declarations remain in the envelope, not recursively dereferenced again here.','proof_acceptance':False,'full_port_complete':False})
freeze=save(H/'freeze.json',{'schema':'persistent_string_promotion_selection_v7_independent_metadata_review_freeze_v1','manifest':manifest,'review':{'path':str(review),'sha256':checked[str(review)]},'metadata_review_passed':True,'input_count':7570,'total_stat_bytes':1638318523,'selected_payload_hashes_verified':False,'current_absence_observed':False,'actual_prepare_executed':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':manifest,'freeze':freeze,'files':len(checked),'metadata_review_passed':True,'full_port_complete':False},sort_keys=True))
