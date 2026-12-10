"""Freeze the finite source/fixture packet; do not inspect actual runtime inputs."""
import datetime,hashlib,json
from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');E=C/'evidence';H=E/'hol-remaining100-success-portable-source-v1'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def ref(p):return {'path':str(p),'sha256':sha(p)}
def save(p,v):
 with p.open('x') as f:json.dump(v,f,sort_keys=True,indent=2,allow_nan=False);f.write('\n')
deps=json.loads((H/'source-dependencies.json').read_bytes())['source_only_dependencies']
for p,h in deps.items():assert sha(Path(p))==h
loader=E/'hol-remaining100-success-preservation-source-v1/exact-source-dispatch-guard.py.txt'
assert sha(loader)=='3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694'
pins={**deps,str(loader):sha(loader)}
names=['worker-body.py.txt','worker.py','build-source.py','worker-delta.diff','source-dependencies.json',
 'recipe-body.py.txt','make-recipe.py','build-recipe-source.py','exact-source-dispatch-guard.py.txt',
 'root-bindings-template.json','test-pure.py','pure-results.json','test-tool-collection.json','CONTRACT.md','freeze-source.py']
for n in names:pins[str(H/n)]=sha(H/n)
r=json.loads((H/'pure-results.json').read_bytes());assert r['total']==118
manifest={'schema':'hol_remaining100_success_portable_source_manifest_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'checked_files':dict(sorted(pins.items())),'checked_source_and_inventory_metadata_only':True,
 'declared_runtime_paths_are_not_source_read_authority':True,'actual_decoder_executed':False,'proof_acceptance':False,'full_port_complete':False}
save(H/'manifest.json',manifest)
freeze={'schema':'hol_remaining100_success_portable_source_freeze_v1','manifest':ref(H/'manifest.json'),
 'worker':ref(H/'worker.py'),'recipe_builder':ref(H/'make-recipe.py'),'tests':ref(H/'pure-results.json'),
 'proof_acceptance':False,'full_port_complete':False};save(H/'freeze.json',freeze)
candidate={'schema':'hol_remaining100_success_portable_source_candidate_v1','manifest':ref(H/'manifest.json'),'freeze':ref(H/'freeze.json'),
 'worker':ref(H/'worker.py'),'recipe_builder':ref(H/'make-recipe.py'),'contract':ref(H/'CONTRACT.md'),
 'binding_template':ref(H/'root-bindings-template.json'),'source_checks_passed':118,
 'actual_binding':None,'actual_recipe':None,'actual_outer':None,'actual_archive':None,'actual_portable_parts':None,
 'actual_job':None,'actual_terminal_collection':None,'independent_source_review':None,'root_source_review':None,
 'ready':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'hol-remaining100-success-portable-source-candidate-v1.json';save(p,candidate)
print(json.dumps({'candidate':ref(p),'manifest':ref(H/'manifest.json'),'freeze':ref(H/'freeze.json'),'whitelist_count':len(pins)},sort_keys=True))
