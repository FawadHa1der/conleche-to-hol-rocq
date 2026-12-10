import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';P=E/'persistent-string-promotion-boundary-preparation-template-correction-v4';H=E/'persistent-string-promotion-boundary-preparation-source-v4'
def put(p,v):
 b=(json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
files=[P/n for n in ('correct-template.py','command-template.json','correction.json','source-tests.json','source-test.stdout.json','source-test.stderr.txt','source-tool-collection.json','freeze.py')]+[H/n for n in ('prepare.py','command-template.json','root-request-template.json','terminal-collection-contract.json','manifest.json','freeze.json')]+[C/'persistent-string-promotion-boundary-preparation-source-candidate-v4.json']
pins={str(p):hashlib.sha256(p.read_bytes()).hexdigest()for p in files}
assert len(pins)==len(files)
assert json.loads((P/'source-tests.json').read_bytes())['total']==10
manifest=put(P/'manifest.json',{'schema':'persistent_string_promotion_capture_template_correction_manifest_v1','checked_files':pins,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=put(P/'freeze.json',{'schema':'persistent_string_promotion_capture_template_correction_freeze_v1','manifest':manifest,'only_template_argv_index_changed':7,'source_unchanged':True,'source_check_count':10,'actual_capture_run':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
candidate=put(C/'persistent-string-promotion-boundary-preparation-template-correction-v4.json',{'schema':'persistent_string_promotion_capture_template_correction_candidate_v1','manifest':manifest,'freeze':freeze,'corrected_template':{'path':str(P/'command-template.json'),'sha256':pins[str(P/'command-template.json')]},'rejected_template':{'path':str(H/'command-template.json'),'sha256':pins[str(H/'command-template.json')]},'unchanged_source':{'path':str(H/'prepare.py'),'sha256':pins[str(H/'prepare.py')]},'independent_and_root_source_clearance_required':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':manifest,'freeze':freeze,'candidate':candidate},sort_keys=True))
