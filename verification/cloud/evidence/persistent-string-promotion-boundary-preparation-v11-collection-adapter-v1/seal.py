import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');O=Path(__file__).parent;I=O/'independent-v1';pins={};F={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,'actual_recollection_or_reader_invoked':False}
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(v):return(json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def read(p,h=None):
 p=str(p);b=Path(p).read_bytes();d=sha(b);assert h is None or d==h,(p,h,d);assert p not in pins or pins[p]==d;pins[p]=d;return b
def write(p,b):
 with p.open('xb')as stream:stream.write(b)
parameters=json.loads(read(O/'independent-seal-parameters.json'));source=O/'recollect.draft01.py';raw=read(source,'689a59a9e6bd0939ad24c0c7e1980f0fa22cb433022d7e6bc148963626348547');assert len(raw)==8922
tests=json.loads(read(O/'test-results.json'));assert tests['check_count']==27 and tests['checks_passed']is True and tests['actual_construct_or_reader_or_validator_called']is False
peer=json.loads(read(I/'review.json',parameters['review_sha256']));assert peer['result']=='pass within stated source-only scope' and peer['proof_acceptance']is False and peer['full_port_complete']is False and peer['selected_source']=={'path':str(source),'sha256':sha(raw),'bytes':len(raw)}
assert peer['check_count']==60 and peer['semantic_rejection_count']==30 and peer['actual_adapter_executed']is False and peer['actual_clock_observed']is False and peer['actual_runtime_or_failure_verified']is False
manifest=json.loads(read(I/'manifest.json',parameters['manifest_sha256']));read(I/'freeze.json',parameters['freeze_sha256'])
for p,v in manifest['analysis_files'].items():assert len(read(p,v['sha256']))==v['bytes']
for p,v in parameters['observed_metadata'].items():assert len(read(p,v['sha256']))==v['bytes']
review={'schema':'promotion_v13_retained_return_recollection_final_source_review_v1','source':{'path':str(source),'sha256':sha(raw),'bytes':len(raw)},'independent_source_review':{'path':str(I/'review.json'),'sha256':parameters['review_sha256']},'source_review_passed':True,'blocking_findings':[],'author_checks':27,'independent_checks':peer['check_count'],'actual_return_arguments_results_session_order_conserved':True,'original_clock_form_timestamps_and_byte_pins_preserved':True,'fresh_root_wrapper_construction_events_only':True,'new_times_not_claimed_as_original_receipt_times':True,'strict_full11_schema_and_external_failure_chronology_not_weakened':True,'root_only_actual_invocation_required':True,'no_capture_or_success_confirmer_or_failure_acceptance_invocation':True,'offline_audit_only':True,**F};write(O/'final-review.json',enc(review))
own=['recollect.draft01.py','test_source.py','test-results.json','tests-tool-return.json','CONTRACT.md','root-invocation-template.json','seal.py','independent-seal-parameters.json','final-review.json'];child=['independent-v1/'+p for p in parameters['files']];allow=sorted(own+child+['manifest.json','freeze.json','commit-allowlist.txt','seal-tool-return.json'])
write(O/'commit-allowlist.txt',('\n'.join(str((O/p).relative_to(R))for p in allow)+'\n').encode())
for p in own+child+['commit-allowlist.txt']:read(O/p)
m={'schema':'promotion_v13_retained_return_recollection_source_manifest_v1','source':review['source'],'source_review_passed':True,'final_review':{'path':str(O/'final-review.json'),'sha256':pins[str(O/'final-review.json')]},'offline_checked_files':dict(sorted(pins.items())),'offline_pin_count':len(pins),'own_packet_allowlist':[str((O/p).relative_to(R))for p in allow],**F};b=enc(m);write(O/'manifest.json',b)
f={'schema':'promotion_v13_retained_return_recollection_source_freeze_v1','source':review['source'],'manifest':{'path':str(O/'manifest.json'),'sha256':sha(b)},'source_review_passed':True,**F};z=enc(f);write(O/'freeze.json',z)
print(json.dumps({'final_review_sha256':pins[str(O/'final-review.json')],'manifest_sha256':sha(b),'freeze_sha256':sha(z),'offline_pins':len(pins),'allowlist_paths':len(allow),**F},sort_keys=True))
