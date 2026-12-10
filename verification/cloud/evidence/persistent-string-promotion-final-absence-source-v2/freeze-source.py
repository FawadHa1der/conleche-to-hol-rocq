"""Finite append-order successor freeze; no actual prepared/scan input reads."""
import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-final-absence-source-v2';OLD=E/'persistent-string-promotion-final-absence-source-v1';PEER=E/'persistent-string-promotion-final-absence-independent-source-v1'
own='build-source.py CONTRACT.md collector.py exact-source-dispatch-guard.py.txt root-disposition-template.json command-template.json collector-delta.diff conservation.json test-fictional.py fictional-results.json source-tool-collection.json freeze-source.py'.split()
assert sorted(p.name for p in H.iterdir())==sorted(own)
source_pins={
 str(E/'hol-remaining100-success-portable-outer-source-v2/launcher.py'):'cb31fb0263a0e8b24e2d5c65227a7de9fbbfea5a42636210b41889c73c829780',
 str(E/'persistent-string-promotion-recovery-gate-source-v8/recovery_operational_v8.py'):'bf174f0efc624744185db32f75a1abc375f6d8d6386eec45a5123e1ed75a4204',
 str(E/'launch-persistent-string-promotion-actual-v6.py'):'15c8c5b4d9881ca6c3dbc00edd88b71ef993608a48a97ad8e7101fb19a6afc42',
 str(E/'hol-remaining100-success-portable-source-v2/worker.py'):'7168d6004360732d37a0f91d2bc3fab5d7e97e53816bb30b88aef0118d5ecab2',
 str(E/'guard-hol-remaining100-completed-audit-v3.py'):'78662532b88691c4624dbd4f79e421cf3078fb819d2d102100dd5e5a4738d902',
 str(C/'linux_job.py'):'d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'}
negative=C/'persistent-string-promotion-final-absence-independent-source-review-v1.json'
expected={**source_pins,str(H/'collector.py'):'423b0228894163350559e8e8160626582ed82ccd6caeae52696c9f31e00559ac',str(OLD/'collector.py'):'ef05c85a8b796618abbb73b77996f9bfccf52c421c97672cf5be731dedb05482',str(negative):'bfffc4a9a483e714d4403dfd6ae65e73a56ccb114a18847646359f8fe8ec0cdf',str(PEER/'append-order-witness.stdout'):'3629cbede8670facc9167effe19652e6f89c58644068e35f55a0866641bbda95'}
external=[Path(p)for p in source_pins]+[OLD/n for n in ['collector.py','test-fictional.py','CONTRACT.md','manifest.json','freeze.json','exact-source-dispatch-guard.py.txt']]+[C/'persistent-string-promotion-final-absence-source-candidate-v1.json',negative,PEER/'append-order-witness.stdout',PEER/'test_append_order_witness.py',PEER/'append-order-witness-tool-collection.json']
pins={}
for p in sorted([H/n for n in own]+external,key=str):
    assert p.is_relative_to(R)and p.is_file()and not p.is_symlink()and p.stat().st_size<64*2**20
    digest=hashlib.sha256(p.read_bytes()).hexdigest();assert str(p)not in expected or digest==expected[str(p)],str(p)
    pins[str(p)]=digest
def ref(p):return {'path':str(p),'sha256':pins[str(p)]}
def save(p,v):
    raw=(json.dumps(v,sort_keys=True,indent=2)+'\n').encode()
    with p.open('xb')as f:f.write(raw)
    return {'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()}
test=json.loads((H/'fictional-results.json').read_bytes());assert(test['total'],test['positive'],test['refusal'])==(45,9,36)and test['actual_process_scan']is False
assert pins[str(H/'exact-source-dispatch-guard.py.txt')]==pins[str(OLD/'exact-source-dispatch-guard.py.txt')]
manifest=save(H/'manifest.json',{'schema':'persistent_string_promotion_final_absence_source_manifest_v2','checked_files':pins,'file_count':len(pins),'fictional_check_count':45,'only_behavioral_delta':'remove global prepared leader ordering requirement','unchanged_function_count':9,'read_scope':'explicit source and blocked V1 source-review/witness evidence only','actual_process_scan':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=save(H/'freeze.json',{'schema':'persistent_string_promotion_final_absence_source_freeze_v2','manifest':manifest,'source':ref(H/'collector.py'),'blocked_V1_independent_review':ref(negative),'fictional_check_count':45,'actual_process_scan':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
candidate=save(C/'persistent-string-promotion-final-absence-source-candidate-v2.json',{'schema':'persistent_string_promotion_final_absence_source_candidate_v2','scope':'source-only append-order correction retaining exact supplied leader vector and unchanged full V8/V6 validation','source':ref(H/'collector.py'),'contract':ref(H/'CONTRACT.md'),'manifest':manifest,'freeze':freeze,'baseline_source':ref(OLD/'collector.py'),'blocked_V1_independent_review':ref(negative),'command_template':ref(H/'command-template.json'),'root_disposition_template':ref(H/'root-disposition-template.json'),'fictional_check_count':45,'prepared_result_field_count':14,'root_disposition_field_count':10,'raw_scan_field_count':7,'absence_projection_field_count':13,'expected_leaders':236,'expected_controls':20,'root_actual_full_preparation_acceptance_required':True,'materializer_source_version_pinned':False,'independent_source_review':None,'root_source_review':None,'actual_prepared_result':None,'actual_root_activation':None,'actual_command_request':None,'actual_scan':None,'actual_terminal_collection':None,'ready':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False})
for path,digest in pins.items():assert hashlib.sha256(Path(path).read_bytes()).hexdigest()==digest,path
print(json.dumps({'candidate':candidate,'manifest':manifest,'freeze':freeze,'source':ref(H/'collector.py'),'contract':ref(H/'CONTRACT.md'),'command_template':ref(H/'command-template.json'),'root_disposition_template':ref(H/'root-disposition-template.json'),'file_count':len(pins),'fictional_check_count':45,'actual_process_scan':False,'proof_acceptance':False,'full_port_complete':False}))
