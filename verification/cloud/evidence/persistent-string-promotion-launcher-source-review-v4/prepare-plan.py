"""Repository metadata only; prepare future outer plan without live reads."""
import copy
import hashlib
import json
from pathlib import Path

ROOT=Path('/workspace/conleche-to-hol-rocq');C=ROOT/'verification/cloud'
E=C/'evidence/persistent-string-promotion-launcher-source-review-v4'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
recipe_path=C/'persistent-string-promotion-launch-candidate-v2.json'
recipe=read(recipe_path)
assert sha(recipe_path)=='668b73a46e6c29d4236b3321c9f4f0cc3cd21349e0bed5f4680c2af24196f727'
root_review=C/'persistent-string-promotion-launch-root-source-review-v2.json'
peer=C/'persistent-string-promotion-launch-independent-review-v2.json'
assert sha(root_review)=='665ad559a0f82b15d02a165235302bcd55f85a30ec58afaca0a348212e27a926'
assert sha(peer)=='8fc5d8a6913ad5ad2c0fc3386f3f79efddaef2330eb17daf99c48f52976d3a61'
prior=read(C/'remaining100-outer-launch-candidate-v4.json')
predecessors=copy.deepcopy(prior['predecessors'])
D=C/'evidence/failed-main-prefix1713-preparation-actual-v1'
diagnosis_path=D/'root-failure-observation.json';diagnosis=read(diagnosis_path)
assert sha(diagnosis_path)=='65e2d9a51bd5f9924f023ad3c6f9281cb326df9548ca27b2c41042fc0d1a6502'
pins={path:row['sha256'] for path,row in diagnosis['diagnostic_snapshots'].items()}
fixture_paths={path:row['snapshot'] for path,row in diagnosis['diagnostic_snapshots'].items()}
for path,digest in pins.items(): assert sha(Path(fixture_paths[path]))==digest
for path in (diagnosis_path,D/'outer-session-collection.json',D/'outer-outcome.json',D/'post-terminal-group-absence.json'):
    pins[str(path)]=sha(path);fixture_paths[str(path)]=str(path)
receipt=read(D/'failed-attempt/receipt.json');outcome=read(D/'outer-outcome.json');absence=read(D/'post-terminal-group-absence.json')
rp=absence['receipt']['path']
assert pins[rp]=='ee60a93ea6d9bb571462c3d29f579043ece40759ac69f2d5d07e2504a7e6b55f'
assert pins[str(D/'post-terminal-group-absence.json')]=='05b8e3694edf33d48cc5e7e34cf12a7b1a8f8492535e8f82df0997654feb9e06'
predecessors['prefix1713']={'failure_control_sha256':pins,'collection_path':str(D/'outer-session-collection.json'),'outcome_path':str(D/'outer-outcome.json'),
    'receipt_path':rp,'request_path':str(Path(rp).with_name('request.json')),'outer_log':outcome['outer_log'],
    'outer_argv':outcome['command_argv'],'worker_argv':receipt['command'],'policy':receipt['policy'],
    'historical_input_sha256':receipt['inputs'],'historical_expected_outputs':receipt['expected_outputs'],
    'raw_evidence_sha256':receipt['evidence_files'],'diagnosis_path':str(diagnosis_path),
    'absence_path':str(D/'post-terminal-group-absence.json'),'observation_count':len(absence['observations']),
    'historical_descriptors_reopened_as_current_proof_inputs':False,
    'scope':'Exact failed preparation scheduling only. No objects, build, proof commands, certificate or successful preparation claimed.'}
plan={'schema':'persistent_string_promotion_conditional_outer_launch_plan_v4','status':'source_only_candidate_pending_outer_reviews',
    'recipe':{'path':str(recipe_path),'sha256':sha(recipe_path)},
    'root_recipe_review':{'path':str(root_review),'sha256':sha(root_review)},
    'independent_recipe_review':{'path':str(peer),'sha256':sha(peer)},
    'launcher':'verification/cloud/evidence/launch-persistent-string-promotion-actual-v4.py',
    'launcher_argv':['python3','-B','verification/cloud/evidence/launch-persistent-string-promotion-actual-v4.py'],
    'cwd':str(ROOT),'command_argv':recipe['command_argv'],'driver_sha256':recipe['driver_sha256'],
    'build':recipe['outer_request_expected']['build'],
    'outer_log':'/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v2.log',
    'outer_evidence':str(C/'evidence/persistent-string-promotion-actual-launch-v2'),
    'expected_request_sha256':recipe['outer_request_expected_sha256'],
    'partial_certificate_sha256':recipe['partial_certificate_sha256'],'resource_contract':recipe['resource_contract'],
    'source_pins':{str(p):sha(p) for p in (recipe_path,root_review,peer,C/'hol_remaining100_snapshot_v2.py',C/'linux_job.py')},
    'predecessors':predecessors,'source_modules':694,'expected_reuse':577,'expected_fresh':117,
    'minimum_headroom_bytes':11*1024**3,'minimum_free_disk_bytes':4*1024**3,
    'all_prior_receipt_groups':39,'disappeared_process_observation_allowed':False,
    'raw_process_observation_validation':True,'strict_JSON':True,
    'failed_generations_eligible_as_origin':False,'automatic_retry':False,
    'actual_preflight':False,'actual_job_started':False,'authorized':False,'ready':False,'proof_acceptance':False,'full_port_complete':False,
    'scope':'Scheduling only after exact native2970, failed694 session58410 and failed prefix preparation21440. New694 source recipe is separately reviewed; original583 remains sole reuse origin. No predecessor proof acceptance, resumed failed generation or new proof acceptance.'}
p=C/'persistent-string-promotion-launcher-candidate-v4.json'
with p.open('x')as f:json.dump(plan,f,indent=2,sort_keys=True,allow_nan=False);f.write('\n')
with (E/'prefix-fixture-paths.json').open('x')as f:json.dump(fixture_paths,f,indent=2,sort_keys=True);f.write('\n')
source=C/'evidence/launch-persistent-string-promotion-actual-v4.py';t=source.read_text();assert t.count('PENDING_PLAN_HASH')==1
source.write_text(t.replace('PENDING_PLAN_HASH',sha(p)))
print(json.dumps({'plan':sha(p),'source':sha(source),'prior_groups':39,'prefix_pins':len(pins)}))
