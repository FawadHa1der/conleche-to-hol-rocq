"""Finite source and root-materialization metadata freeze; no operational reads."""
import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq'); C=R/'verification/cloud'; E=C/'evidence'
H=E/'hol-remaining100-success-portable-outer-source-v1'; W=E/'hol-remaining100-success-portable-source-v2'
own='''retained-history-check-v1.json finalize-source-tool-collection.json check-retained-history-v1.py
launcher-draft-v2.py build-draft.py test-inherited-final-pure.py test-history-pure.py history-functions.py.txt
history-pure-results-draft.json fixture-adaptations.json launcher.py outer-command-template.json conservation.json
prepare-final-tests.py history-final-pure-results.json root-disposition-template.json launcher-draft.py
test-boundary-final-pure.py inherited-final-pure-results.json CONTRACT.md outer-delta.diff finalize-source.py
test-history-final-pure.py draft-checks-tool-collection.json build-draft-v2.py boundary-final-pure-results.json
exact-source-dispatch-guard.py.txt final-test-tool-collection.json freeze-source.py'''.split()
external=[
 E/'hol-remaining100-success-preservation-outer-source-v2/launcher.py',
 E/'hol-remaining100-success-preservation-outer-source-v2/CONTRACT.md',
 E/'hol-remaining100-success-preservation-outer-source-v2/test-inherited-outer-pure.py',
 E/'hol-remaining100-success-preservation-outer-source-v2/test-boundary-pure.py',
 E/'hol-remaining100-success-preservation-source-v1/launcher.py',
 W/'worker.py',W/'make-recipe.py',W/'CONTRACT.md',W/'manifest.json',W/'freeze.json',W/'exact-source-dispatch-guard.py.txt',
 E/'hol-remaining100-success-portable-source-v1/CONTRACT.md',
 C/'hol-remaining100-success-portable-source-candidate-v2.json',
 C/'hol-remaining100-success-portable-independent-source-review-v2.json',
 E/'hol-remaining100-success-portable-independent-source-v2/manifest.json',
 E/'hol-remaining100-success-portable-independent-source-v2/freeze.json',
 E/'hol-remaining100-success-portable-independent-source-freeze-collection-v2.json',
 C/'hol-remaining100-success-portable-root-source-review-v2.json',
 E/'guard-hol-remaining100-completed-audit-v3.py',C/'linux_job.py',
 E/'hol-remaining100-success-portable-binding-v1/historical-history.json',
 E/'hol-remaining100-success-portable-binding-v1/root-bindings.json',
 E/'hol-remaining100-success-portable-binding-v1/root-concrete-recipe.json',
 E/'hol-remaining100-success-portable-binding-v1/root-materialization-observation.json']
assert sorted(p.name for p in H.iterdir())==sorted(own),'complete source packet membership'
expected={
 str(H/'launcher.py'):'dfd0c858460f8e733dcf13953a931dbe94e0fb1e6768116646aee34c11dce0f0',
 str(W/'worker.py'):'7168d6004360732d37a0f91d2bc3fab5d7e97e53816bb30b88aef0118d5ecab2',
 str(W/'make-recipe.py'):'19d21ec0eecb3b2ad97a3f12e8fc58150c8c08fd90733d8aecd5c0ac1e4f64b7',
 str(C/'hol-remaining100-success-portable-root-source-review-v2.json'):'c3cab13ca841247a8b399507f13dc699d023b5a561f8b613463b3023f96f0a71',
 str(E/'hol-remaining100-success-portable-binding-v1/root-bindings.json'):'b83f0f363482a7423a969dee7c89481a78b3abd4cd28ac689f29fbfcb21df350',
 str(E/'hol-remaining100-success-portable-binding-v1/root-concrete-recipe.json'):'4993ae0aa073d6d6bd7898a3b00cbe7ea8099d5e1be04d85714fcf21eb487579',
 str(E/'hol-remaining100-success-portable-binding-v1/historical-history.json'):'8fbcb5d23b069dc80a00f091356fb7d25495164e008ed3362f63d521b8196835',
 str(E/'hol-remaining100-success-portable-binding-v1/root-materialization-observation.json'):'e4a494d2c08f1e6e2882aa6ce26001ebda3d9512d0c4da8559aa6f31c3e8b9bc',
 str(C/'hol-remaining100-success-portable-independent-source-review-v2.json'):'bd705e2085a988691c5ac6e47e221e09185c63a58a1a2a1b9dc06dc9749540f9'}
paths=sorted(set([H/name for name in own]+external),key=str);pins={};sizes={}
for p in paths:
 assert p.is_relative_to(R) and p.is_file() and not p.is_symlink() and p.stat().st_size<64*2**20
 raw=p.read_bytes();digest=hashlib.sha256(raw).hexdigest();assert str(p)not in expected or digest==expected[str(p)],str(p)
 pins[str(p)]=digest;sizes[str(p)]=len(raw)
def save(p,value):
 raw=(json.dumps(value,sort_keys=True,indent=2)+'\n').encode()
 with p.open('xb')as f:f.write(raw)
 return {'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()}
def ref(p):return {'path':str(p),'sha256':pins[str(p)]}
tests=[json.loads((H/n).read_bytes()) for n in ['history-final-pure-results.json','inherited-final-pure-results.json','boundary-final-pure-results.json']]
assert [x['total']for x in tests]==[37,35,20]
assert all(x['proof_acceptance']is False and x['full_port_complete']is False for x in tests)
manifest=save(H/'manifest.json',{'schema':'hol_remaining100_success_portable_outer_source_manifest_v1','checked_files':pins,'file_bytes':sum(sizes.values()),'file_count':len(pins),'read_scope':'explicit source and root materialization metadata; runtime map labels not dereferenced','source_test_count':92,'actual_decoder_outer_archive_process_resource_or_lock_calls':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=save(H/'freeze.json',{'schema':'hol_remaining100_success_portable_outer_source_freeze_v1','manifest':manifest,'source':ref(H/'launcher.py'),'concrete_recipe':ref(E/'hol-remaining100-success-portable-binding-v1/root-concrete-recipe.json'),'historical_history':ref(E/'hol-remaining100-success-portable-binding-v1/historical-history.json'),'source_test_count':92,'actual_operational_execution':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
candidate=save(C/'hol-remaining100-success-portable-outer-source-candidate-v1.json',{'schema':'hol_remaining100_success_portable_outer_source_candidate_v1','scope':'source-only fixed serial outer for reviewed decoderV2 and root-bound20-input recipe; no actual scheduling','outer':ref(H/'launcher.py'),'contract':ref(H/'CONTRACT.md'),'manifest':manifest,'freeze':freeze,'worker':ref(W/'worker.py'),'worker_root_source_review':ref(C/'hol-remaining100-success-portable-root-source-review-v2.json'),'concrete_recipe':ref(E/'hol-remaining100-success-portable-binding-v1/root-concrete-recipe.json'),'historical_history':ref(E/'hol-remaining100-success-portable-binding-v1/historical-history.json'),'source_test_count':92,'exact_input_count':20,'exact_output_count':5,'historical_leaders':235,'historical_controls':18,'historical_record_is_live_absence':False,'independent_source_review':None,'root_source_review':None,'actual_root_activation':None,'actual_command_request':None,'actual_session':None,'actual_terminal_collection':None,'actual_output_parts':None,'ready':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False})
for path,digest in pins.items():assert hashlib.sha256(Path(path).read_bytes()).hexdigest()==digest,path
print(json.dumps({'candidate':candidate,'manifest':manifest,'freeze':freeze,'outer_sha256':pins[str(H/'launcher.py')],'file_count':len(pins),'source_test_count':92,'actual_operational_execution':False,'proof_acceptance':False,'full_port_complete':False}))
