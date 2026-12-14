"""Freeze failure-validator source review; do not execute the actual validator."""
import argparse,ast,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';O=Path(__file__).parent
p=argparse.ArgumentParser();p.add_argument('--peer-path',required=True);p.add_argument('--peer-sha',required=True);a=p.parse_args()
assert sys.flags.isolated and sys.dont_write_bytecode
checked={};sizes={}
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.is_file()and not p.is_symlink();b=p.read_bytes();assert len(b)<=16*2**20
 sha=hashlib.sha256(b).hexdigest();assert h is None or h==sha
 assert str(p)not in checked or checked[str(p)]==sha;checked[str(p)]=sha;sizes[str(p)]=len(b);return b
def doc(p,h=None):return json.loads(read(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def save(name,d):
 q=O/name;b=(json.dumps(d,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
 with q.open('xb')as f:f.write(b)
 return {'path':str(q),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
source=O/'validate_failure.draft03.py';b=read(source,'4c449c03102a5d74ded4f2a7425dfe36f120fef8b5ada5e772b3acf1857eb0ac');ast.parse(b)
inputs=doc(O/'INPUTS.json','1c59012d30c89c4378b044d3b3f4d108e968e5b4eebd631d49e69cfb8be0255e')
assert len(inputs['refs'])==25 and sum(r['bytes']for r in inputs['refs'].values())==41556304
peer_path=Path(a.peer_path);assert peer_path.parent==O/'independent-v1'
peer=doc(peer_path,a.peer_sha);assert peer['source_review_passed']is True and peer['blocking_findings']==[]
assert peer['proof_acceptance']is peer['full_port_complete']is False
for p,h in peer['checked_files'].items():read(p,h)
for name in ['validate_failure.py','validate_failure.draft02.py','validate_failure.draft03.py','test_source.py','test_source-v2.py','test_source-v3.py','test-results.json','test-results-v2.json','test-results-v3.json','tests-v1-tool-return.json','tests-v2-tool-return.json','tests-v3-tool-return.json','README.md','seal.py']:read(O/name)
author=doc(O/'test-results-v3.json');assert author['checks_passed']is True and author['check_count']==32 and author['source']==ref(source)
assert author['actual_capture_validator_invoked']is author['actual_capture_metadata_compared_or_accepted']is False
review=save('final-review.json',{'schema':'promotion_v13_initial_capture_failure_validator_source_final_v1','source':ref(source),'fixed_metadata_inputs':ref(O/'INPUTS.json'),'independent_source_review':ref(peer_path),'source_review_passed':True,'blocking_findings':[],'author_fictional_checks':32,'fixed_metadata_files':25,'fixed_metadata_bytes':41556304,'full11_helper_adaptation':'Exactly terminal exit predicate0 to1, remaining eight pure helper source definitions preserved.','strict_failed_terminal_issuer_and_quiescence_checks':True,'first_journal_inventory_maps_compared_only_when_root_invokes':True,'actual_validator_invoked':False,'actual_failure_disposition_issued':False,'actual_capture_metadata_accepted':False,'selected_nonmetadata_payload_file_contents_read_by_source_checks':False,'provider_prepare_or_runtime_consumer_called':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
read(review['path'],review['sha256'])
manifest=save('manifest.json',{'schema':'promotion_v13_initial_capture_failure_validator_source_manifest_v1','files':dict(sorted(checked.items())),'file_count':len(checked),'total_bytes':sum(sizes.values()),'source_review_provenance_only':True,'actual_input_references_not_recursively_opened_by_seal':True,'proof_acceptance':False,'full_port_complete':False})
freeze=save('freeze.json',{'schema':'promotion_v13_initial_capture_failure_validator_source_freeze_v1','final_review':review,'manifest':manifest,'source':ref(source),'independent_source_review':ref(peer_path),'source_review_passed':True,'actual_validator_invoked':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'final_review':review,'manifest':manifest,'freeze':freeze,'metadata_files':len(checked),'full_port_complete':False},sort_keys=True))
