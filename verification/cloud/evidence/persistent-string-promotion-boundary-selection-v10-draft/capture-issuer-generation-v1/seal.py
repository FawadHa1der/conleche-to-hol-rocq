"""Seal source-only held issuer evidence without invoking the issuer."""
import hashlib,json,sys
from pathlib import Path
O=Path(__file__).parent;P=O.parent/'capture-issuer-independent-v1';checked={};sizes={}
def read(p,h=None):
 p=Path(p);assert p.is_file()and not p.is_symlink()and p.stat().st_size<=16*2**20
 b=p.read_bytes();s=hashlib.sha256(b).hexdigest();assert h is None or h==s
 assert str(p)not in checked or checked[str(p)]==s;checked[str(p)]=s;sizes[str(p)]=len(b);return b
def doc(p,h=None):return json.loads(read(p,h))
def enc(v):return(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def ref(p):return{'path':str(p),'sha256':checked[str(p)]}
def save(name,v):
 b=enc(v);p=O/name
 with p.open('xb')as f:f.write(b)
 return{'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
assert sys.flags.isolated and sys.dont_write_bytecode
generation=doc(O/'source-generation.json','f095d24cff247dca6ebdca9b6c2f95595d6acf7b36f793f008dbfeb423343441')
tests=doc(O/'test-results.json','6a4c05f51accc1bfefd2bf36d5891ad7aaa97ea435d4d5760b95c4531fa33231')
peer=doc(P/'review.json','965758d37f7cc519f3e75bdbead18d4a2937f91f5d45f9dd28a9a4bcc2946bed')
peer_manifest=doc(P/'manifest.json','58e30ec59af310c7c078658fca2f8d146b319da42b23fb8262f9251f5be4269e')
doc(P/'freeze.json','d33a5b90903d93ff3581c9cef7416dea71e075da1f91af0a3a89ab43a5ae3dca')
for p,h in generation['checked_source_metadata'].items():read(p,h)
for p,h in peer_manifest['files'].items():read(p,h)
for name in ('generate.py','test_generate.py','seal.py','issue-request.held.py','parameters.json','generation-tool-return.json','tests-tool-return.json','REVIEW.md'):read(O/name)
assert peer['source_review_passed']is tests['source_review_passed']is True and peer['blocking_findings']==tests['blocking_findings']==[]
assert peer['source']==ref(O/'issue-request.held.py')and peer['generator']==ref(O/'generate.py')and peer['source_generation']==ref(O/'source-generation.json')
assert peer['candidate_imported_or_executed']is peer['actual_request_issued']is peer['root_launch_created_or_written']is False
assert tests['check_count']==52 and peer['check_count']==162
assert doc(O/'generation-tool-return.json')['exit_code']==doc(O/'tests-tool-return.json')['exit_code']==0
contract=doc(peer['directory_contract']['path'],peer['directory_contract']['sha256'])
assert contract['direct_child_limit']==32 and contract['planned_fixed_count']==6 and contract['necessary_count_equation']=='6 + q + a <= 32; equivalently q + a <= 26'
assert contract['no_poll_or_evidence_pruning_to_fit_cap']is True and contract['future_census_admitted']is False
for record in(generation,tests,peer,contract):assert all(record[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete'))
manifest=save('manifest.json',{'schema':'promotion_v13_concrete_capture_issuer_source_manifest_v1','files':dict(sorted(checked.items())),'file_count':len(checked),'bytes':sum(sizes.values()),'candidate':ref(O/'issue-request.held.py'),'generator':ref(O/'generate.py'),'independent_review':ref(P/'review.json'),'directory_contract':peer['directory_contract'],'actual_control_invoked':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=save('freeze.json',{'schema':'promotion_v13_concrete_capture_issuer_source_freeze_v1','manifest':manifest,'candidate':ref(O/'issue-request.held.py'),'source_generation':ref(O/'source-generation.json'),'author_tests':ref(O/'test-results.json'),'independent_review':ref(P/'review.json'),'all_metadata_pins_rehashed':True,'author_checks':52,'independent_checks':162,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':manifest,'freeze':freeze,'source_metadata_files':len(checked),'author_checks':52,'independent_checks':162,'runtime_admission':False,'full_port_complete':False},sort_keys=True))
