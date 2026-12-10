"""Freeze additive source correction, never runtime records."""
import datetime,hashlib,json
from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');E=C/'evidence'
H=E/'hol-remaining100-success-portable-source-v2';OLD=E/'hol-remaining100-success-portable-source-v1'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def ref(p):return {'path':str(p),'sha256':sha(p)}
def save(p,v):
 with p.open('x') as f:json.dump(v,f,sort_keys=True,indent=2,allow_nan=False);f.write('\n')
assert sha(OLD/'manifest.json')=='bf798a68bf0d7e7564557316a528f96ed9305239615d7b38b4d6a5e6f11f9af1'
pins=json.loads((OLD/'manifest.json').read_bytes())['checked_files']
pins.update(json.loads((H/'source-dependencies.json').read_bytes())['source_only_dependencies'])
for p,h in pins.items():assert sha(Path(p))==h
for p in (OLD/'manifest.json',OLD/'freeze.json',C/'hol-remaining100-success-portable-source-candidate-v1.json'):
 pins[str(p)]=sha(p)
names=['build-source.py','worker.py','make-recipe.py','worker-delta.diff','recipe-delta.diff','source-dependencies.json',
 'exact-source-dispatch-guard.py.txt','root-bindings-template.json','test-inherited-pure.py','test-focused-pure.py',
 'inherited-pure-results.json','pure-results.json','test-tool-collection.json','CONTRACT.md','freeze-source.py']
for n in names:pins[str(H/n)]=sha(H/n)
r=json.loads((H/'pure-results.json').read_bytes());assert r['combined_total']==272
manifest={'schema':'hol_remaining100_success_portable_source_manifest_v2','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'checked_files':dict(sorted(pins.items())),'checked_source_and_inventory_metadata_only':True,'all_v1_frozen_bytes_unchanged':True,
 'declared_runtime_paths_are_not_source_read_authority':True,'actual_decoder_executed':False,'proof_acceptance':False,'full_port_complete':False};save(H/'manifest.json',manifest)
freeze={'schema':'hol_remaining100_success_portable_source_freeze_v2','manifest':ref(H/'manifest.json'),'worker':ref(H/'worker.py'),
 'recipe_builder':ref(H/'make-recipe.py'),'tests':ref(H/'pure-results.json'),'proof_acceptance':False,'full_port_complete':False};save(H/'freeze.json',freeze)
candidate={'schema':'hol_remaining100_success_portable_source_candidate_v2','manifest':ref(H/'manifest.json'),'freeze':ref(H/'freeze.json'),
 'worker':ref(H/'worker.py'),'recipe_builder':ref(H/'make-recipe.py'),'contract':ref(H/'CONTRACT.md'),'binding_template':ref(H/'root-bindings-template.json'),
 'superseded_source_candidate':ref(C/'hol-remaining100-success-portable-source-candidate-v1.json'),
 'source_checks_passed':272,'v1_identity_gap_corrected':True,'v1_cleared_for_execution':False,
 'actual_binding':None,'actual_recipe':None,'actual_outer':None,'actual_archive':None,'actual_portable_parts':None,
 'actual_job':None,'actual_terminal_collection':None,'independent_source_review':None,'root_source_review':None,
 'ready':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'hol-remaining100-success-portable-source-candidate-v2.json';save(p,candidate)
print(json.dumps({'candidate':ref(p),'manifest':ref(H/'manifest.json'),'freeze':ref(H/'freeze.json'),'whitelist_count':len(pins)},sort_keys=True))
