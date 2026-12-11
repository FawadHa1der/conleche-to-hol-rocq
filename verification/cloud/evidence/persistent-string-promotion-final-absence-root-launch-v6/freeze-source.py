"""Freeze the finite source candidate before any actual activation or scan."""
import hashlib,json
from pathlib import Path
O=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-final-absence-root-launch-v6')
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def save(path,value):
    raw=(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
    with path.open('xb')as f:f.write(raw)
    return {'path':str(path),'sha256':hashlib.sha256(raw).hexdigest()}
checks=json.loads((O/'final-source-checks.json').read_bytes());assert checks['total']==43
owned=['issue-request.py','confirm-scan.py','source-generation.json','source-build-tool-collection.json','check-final-source.py','source-context.json','final-source-checks.json','source-checks-tool-collection.json','SOURCE_CONTRACT.md','freeze-source.py']
pins=dict(checks['checked_source_and_metadata_files'])
for p,d in pins.items():assert digest(Path(p))==d
for name in owned:pins[str(O/name)]=digest(O/name)
for name in ['source-build-tool-collection.json','source-checks-tool-collection.json']:assert json.loads((O/name).read_bytes())['tool_result']['exit_code']==0
manifest=save(O/'source-manifest.json',{'schema':'persistent_string_promotion_final_absence_launch_v6_source_manifest_v1','files':dict(sorted(pins.items())),'owned_source_files':[str(O/name)for name in owned],'file_count':len(pins),'actual_scan_or_activation':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=save(O/'source-freeze.json',{'schema':'persistent_string_promotion_final_absence_launch_v6_source_freeze_v1','manifest':manifest,'source_checks':43,'issue_source':{'path':str(O/'issue-request.py'),'sha256':digest(O/'issue-request.py')},'confirm_source':{'path':str(O/'confirm-scan.py'),'sha256':digest(O/'confirm-scan.py')},'source_context':{'path':str(O/'source-context.json'),'sha256':digest(O/'source-context.json')},'independent_and_root_final_source_review_pending':True,'actual_scan_or_activation':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':manifest,'freeze':freeze,'file_count':len(pins),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
