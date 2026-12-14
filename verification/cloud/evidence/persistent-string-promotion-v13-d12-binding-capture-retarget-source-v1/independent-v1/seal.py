"""Seal only the completed finite independent source review."""
import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');D=R/'verification/cloud/evidence/persistent-string-promotion-v13-d12-binding-capture-retarget-source-v1/independent-v1'
def enc(d):return(json.dumps(d,sort_keys=True,indent=2)+'\n').encode()
def desc(p):
 b=p.read_bytes();return {'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
own=['check.py','review.json','baseline-source-read-tool-return.json','baseline-ast-tool-return.json','companion-choice-tool-return.json','draft01-source-read-tool-return.json','MAT-source-metadata-tool-return.json','selected-delta-tool-return.json','checks-initial-tool-return.json','checks-terminal-tool-return.json','README.md','seal.py','commit-allowlist.txt','manifest.json','freeze.json','seal-tool-return.json']
relative=[str((D/n).relative_to(R))for n in own]
with (D/'commit-allowlist.txt').open('xb')as f:f.write(('\n'.join(relative)+'\n').encode())
report=json.loads((D/'review.json').read_bytes())
assert report['source_review_passed'] is True and report['blocking_findings']==[]
assert report['check_count']==328 and report['semantic_rejection_count']==25 and report['guard_events']==[]
assert report['full_port_complete'] is False
analysis={str(D/n):desc(D/n)for n in own if n not in ['manifest.json','freeze.json','seal-tool-return.json']}
manifest={'schema':'promotion_v13_D12_retarget_independent_source_manifest_v1','analysis_files':analysis,'own_added_file_allowlist':relative,'selected_source':report['selected_source'],'selected_review':{'path':str(D/'review.json'),**desc(D/'review.json')},'trailing_tool_return':'seal-tool-return.json (outside self-hashing closure)','source_review_passed':True,'binding_history_capture_or_request_generated':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
with (D/'manifest.json').open('xb')as f:f.write(enc(manifest))
freeze={'schema':'promotion_v13_D12_retarget_independent_source_freeze_v1','manifest':{'path':str(D/'manifest.json'),**desc(D/'manifest.json')},'selected_review':{'path':str(D/'review.json'),**desc(D/'review.json')},'selected_source':report['selected_source'],'own_file_count':len(own),'trailing_tool_return':'seal-tool-return.json (outside self-hashing closure)','runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
with (D/'freeze.json').open('xb')as f:f.write(enc(freeze))
assert (D/'commit-allowlist.txt').read_text().splitlines()==relative
print(json.dumps({'manifest':{'path':str(D/'manifest.json'),**desc(D/'manifest.json')},'freeze':{'path':str(D/'freeze.json'),**desc(D/'freeze.json')},'allowlist':{'path':str(D/'commit-allowlist.txt'),**desc(D/'commit-allowlist.txt')},'own_added_file_count':len(own),'full_port_complete':False},sort_keys=True))
