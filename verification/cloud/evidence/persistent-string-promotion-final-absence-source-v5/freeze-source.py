"""Close this source-only packet and explicit source dependencies."""
import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-final-absence-source-v5'
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def save(path,value):
    raw=(json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
    with path.open('xb')as f:f.write(raw)
    return {'path':str(path),'sha256':hashlib.sha256(raw).hexdigest()}
owned=[p for p in H.iterdir()if p.is_file()and p.name not in ['manifest.json','freeze.json','freeze-tool-collection.json']]
deps=[E/'persistent-string-promotion-final-absence-source-v4'/n for n in ['collector.py','command-template.json','root-disposition-template.json','terminal-collection-contract.json']]
deps += [E/'persistent-string-promotion-recovery-gate-source-v10/recovery_operational_v10.py',E/'persistent-string-promotion-recovery-gate-source-v11/recovery_operational_v11.py',E/'hol-remaining100-success-portable-outer-source-v2/launcher.py',E/'hol-remaining100-success-portable-source-v2/worker.py',E/'guard-hol-remaining100-completed-audit-v3.py',E/'launch-persistent-string-promotion-actual-v6.py',C/'linux_job.py',E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py']
checks=json.loads((H/'source-checks.json').read_bytes());assert checks['total']==49 and all(v['passed']for v in checks['checks'])
for name in ['build-tool-collection.json','test-tool-collection.json']:assert json.loads((H/name).read_bytes())['tool_result']['exit_code']==0
pins={str(p):digest(p)for p in sorted(owned+deps)}
manifest=save(H/'manifest.json',{'schema':'persistent_string_promotion_final_absence_source_v5_manifest_v1','checked_files':pins,'owned_files':[str(p)for p in sorted(owned)],'source_only':True,'actual_scan_or_activation':False,'proof_acceptance':False,'full_port_complete':False})
freeze=save(H/'freeze.json',{'schema':'persistent_string_promotion_final_absence_source_v5_freeze_v1','manifest':manifest,'checked_files_count':len(pins),'owned_file_count':len(owned),'author_checks':49,'root_source_review':{'path':str(C/'persistent-string-promotion-final-absence-root-source-review-v5.json'),'sha256':None},'source_review_clearance_claimed':False,'actual_scan_or_activation':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':manifest,'freeze':freeze,'checked_files_count':len(pins),'owned_file_count':len(owned),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
