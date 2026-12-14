"""Finite source packet seal; no actual metadata verifier invocation."""
import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');O=Path(__file__).parent;I=O/'independent-v1';pins={};F={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,'actual_failure_validator_or_reader_invoked':False,'actual_success_confirmer_invoked':False,'actual_absence_or_payload_scan_performed':False}
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(x):return(json.dumps(x,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def read(p,h=None):
 p=str(p);b=Path(p).read_bytes();d=sha(b);assert h is None or h==d,(p,h,d);assert p not in pins or pins[p]==d;pins[p]=d;return b
def write(p,b):
 with p.open('xb')as f:f.write(b)
parameters=json.loads(read(O/'independent-seal-parameters.json'));source=O/'validate_failure.draft01.py';raw=read(source,'bcf49db17956143b672eda352d2d815aaaa9349f9c944989bad22ec96b1296ee');assert len(raw)==24701
con=json.loads(read(O/'conservation.json','7aceaaa324e71891a67f084f1cdc9a69998600a0a23bf51b655685d84003b151'));assert con['check_count']==155 and con['actual_failure_validator_or_reader_invoked']is False
for p,h in con['offline_checked_files'].items():read(p,h)
inputs=json.loads(read(O/'INPUTS.json','6c76d3700cf6acf532f0cc8b236a52a8c54fb600194406d79f05b80964bbd54d'));assert len(inputs['refs'])==34 and sum(r['bytes']for r in inputs['refs'].values())==41697320
for ref in inputs['refs'].values():assert len(read(ref['path'],ref['sha256']))==ref['bytes']<=16*2**20
tests=json.loads(read(O/'test-results.json'));assert tests['check_count']==39 and tests['checks_passed']is True and tests['actual_capture_validator_invoked']is False
rawpeer=json.loads(read(I/'review.json','0d0bcd08a8caaa63384418219e8a8b537702e9bc1822a764424499d3bc7d57ca'));assert rawpeer['check_count']==110 and rawpeer['semantic_rejection_count']==67
peer=json.loads(read(I/'review-final.json',parameters['review_final_sha256']));assert peer['source_review_passed']is True and peer['blocking_findings']==[] and peer['proof_acceptance']is False and peer['full_port_complete']is False
manifest=json.loads(read(I/'manifest.json',parameters['manifest_sha256']));read(I/'freeze.json',parameters['freeze_sha256'])
for p,v in manifest['analysis_files'].items():assert len(read(p,v['sha256']))==v['bytes']
own=['author.py','recollection.fragment.py','INPUTS.json','validate_failure.draft01.py','conservation.json','author-tool-return.json','test_source.py','test-results.json','tests-tool-return.json','CONTRACT.md','root-invocation-template.json','seal.py','independent-seal-parameters.json'];child=['independent-v1/'+p for p in parameters['files']]
review={'schema':'promotion_v13_retry_failure_metadata_final_source_review_v2','source':con['source'],'fixed_metadata_inputs':con['inputs'],'baseline_source':con['baseline_source'],'source_review_passed':True,'blocking_findings':[],'independent_source_review':{'path':str(I/'review-final.json'),'sha256':parameters['review_final_sha256']},'author_source_checks':155,'author_fictional_protocol_checks':39,'independent_checks':110,'independent_semantic_rejections':67,'metadata_file_count':34,'metadata_bytes':41697320,'unchanged_historical_functions':con['unchanged_historical_functions'],'reviewed_reader_copied_byte_identically':True,'strict_full11_and_chronology_preserved':True,'original_and_fresh_collections_bound_separately':True,'actual_failure_classification':'KeyError source_root at V13 G7 template lookup','old_missing_dependency_claim_not_reused':True,'output_absence_checked':False,'root_only_actual_invocation_required':True,'actual_failure_metadata_accepted':False,'actual_full_preparation_accepted':False,'offline_audit_only':True,**F};write(O/'final-review.json',enc(review));own.append('final-review.json')
allow=sorted(own+child+['manifest.json','freeze.json','commit-allowlist.txt','seal-tool-return.json']);write(O/'commit-allowlist.txt',('\n'.join(str((O/p).relative_to(R))for p in allow)+'\n').encode())
for p in own+child+['commit-allowlist.txt']:read(O/p)
m={'schema':'promotion_v13_retry_failure_metadata_source_manifest_v2','source':con['source'],'fixed_metadata_inputs':con['inputs'],'source_review_passed':True,'final_review':{'path':str(O/'final-review.json'),'sha256':pins[str(O/'final-review.json')]},'offline_checked_files':dict(sorted(pins.items())),'offline_pin_count':len(pins),'own_packet_allowlist':[str((O/p).relative_to(R))for p in allow],**F};b=enc(m);write(O/'manifest.json',b)
f={'schema':'promotion_v13_retry_failure_metadata_source_freeze_v2','source':con['source'],'manifest':{'path':str(O/'manifest.json'),'sha256':sha(b)},'source_review_passed':True,'root_actual_failure_acceptance_pending':True,**F};z=enc(f);write(O/'freeze.json',z)
print(json.dumps({'source_sha256':sha(raw),'final_review_sha256':pins[str(O/'final-review.json')],'manifest_sha256':sha(b),'freeze_sha256':sha(z),'offline_pins':len(pins),'allowlist_paths':len(allow),**F},sort_keys=True))
