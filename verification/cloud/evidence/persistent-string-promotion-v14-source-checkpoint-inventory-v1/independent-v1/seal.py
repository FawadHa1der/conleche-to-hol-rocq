"""Seal only this finite independent review packet."""
import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq')
D=R/'verification/cloud/evidence/persistent-string-promotion-v14-source-checkpoint-inventory-v1/independent-v1'
def encode(x):return(json.dumps(x,sort_keys=True,indent=2)+'\n').encode()
def desc(p):
 b=p.read_bytes()
 return {'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
own=['check.py','review.json','selection-shapes-tool-return.json','support-shapes-tool-return.json','parent-source-read-tool-return.json','checks-tool-return.json','README.md','seal.py','commit-allowlist.txt','manifest.json','freeze.json','seal-tool-return.json']
relative=[str((D/n).relative_to(R))for n in own]
with (D/'commit-allowlist.txt').open('xb')as f:f.write(('\n'.join(relative)+'\n').encode())
analysis={str(D/n):desc(D/n)for n in own if n not in ['manifest.json','freeze.json','seal-tool-return.json']}
review=json.loads((D/'review.json').read_bytes())
assert review['source_review_passed'] is True and review['blocking_findings']==[]
assert review['selected_file_count']==126 and review['shallow_support_file_count']==28
assert review['full_port_complete'] is False
manifest={'schema':'promotion_v14_checkpoint_inventory_independent_manifest_v1','analysis_files':analysis,'own_added_file_allowlist':relative,'selected_review':{'path':str(D/'review.json'),**desc(D/'review.json')},'selected_source':{'path':str(D/'check.py'),**desc(D/'check.py')},'trailing_tool_return':'seal-tool-return.json (outside self-hashing closure)','source_or_metadata_only':True,'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
with (D/'manifest.json').open('xb')as f:f.write(encode(manifest))
freeze={'schema':'promotion_v14_checkpoint_inventory_independent_freeze_v1','manifest':{'path':str(D/'manifest.json'),**desc(D/'manifest.json')},'selected_review':{'path':str(D/'review.json'),**desc(D/'review.json')},'own_file_count':len(own),'trailing_tool_return':'seal-tool-return.json (outside self-hashing closure)','proof_acceptance':False,'full_port_complete':False}
with (D/'freeze.json').open('xb')as f:f.write(encode(freeze))
assert (D/'commit-allowlist.txt').read_text().splitlines()==relative
print(json.dumps({'manifest':{'path':str(D/'manifest.json'),**desc(D/'manifest.json')},'freeze':{'path':str(D/'freeze.json'),**desc(D/'freeze.json')},'allowlist':{'path':str(D/'commit-allowlist.txt'),**desc(D/'commit-allowlist.txt')},'own_added_file_count':len(own),'full_port_complete':False},sort_keys=True))
