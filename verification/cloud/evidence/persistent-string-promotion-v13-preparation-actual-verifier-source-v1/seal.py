"""Freeze source-only parameterized verifier, preserving all draft evidence."""
import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';O=Path(__file__).parent.resolve();P=O/'verifier-independent-v1';checked={};sizes={}
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.is_file()and not p.is_symlink();raw=p.read_bytes();assert len(raw)<=16*2**20;sha=hashlib.sha256(raw).hexdigest();assert h is None or sha==h,(p,sha,h);assert str(p)not in checked or checked[str(p)]==sha;checked[str(p)]=sha;sizes[str(p)]=len(raw);return raw
def doc(p,h=None):return json.loads(read(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def save(p,value):
 raw=(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(raw)
 return {'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()}
peer=doc(P/'review.json','7217065100f9c54f30eb88091d1f9d8836ca6e614f90cf7d95863444ed1479e9');assert peer['source_review_passed']is True and peer['blocking_findings']==[]
manifest=doc(P/'manifest.json','0e0be4e4d591750562d2e87faf847c9ad0e2dfde623224133903fbbf8c8e6e50')
for p,h in manifest['files'].items():read(p,h)
doc(P/'freeze.json','c86bca1ab88372889f75bce91cf6018405b85782184a7bce7379db2d63c29fa9')
author=doc(O/'test-results-v2.json');assert author['source_tests_passed']is True and author['check_count']==599 and author['full_actual_verification_attempted']is False
read(O/'verifier.draft02.py','fd55952c5cadab0c17c5a2a07a3cb162dbab505f56fca0394684a2e95c28e10d')
# Finite author packet and two completed independent packets only.
for directory in [O,O/'reader-domain-independent-v1',P]:
 for p in sorted(directory.iterdir()):
  if p.is_dir():assert p in [O/'reader-domain-independent-v1',P];continue
  assert p.name not in ['manifest.json','freeze.json','final-review.json','commit-allowlist.txt']or directory!=O
  read(p)
record={'schema':'promotion_v13_preparation_actual_verifier_source_final_v1','source':ref(O/'verifier.draft02.py'),'independent_source_review':ref(P/'review.json'),'author_source_helper_checks':599,'independent_source_helper_checks':653,'source_review_passed':True,'blocking_findings':[],'draft01_shadowing_failure_preserved':True,'pure_immutable_metadata_api':True,'explicit_finite_metadata_domain':True,'expected_root_acceptance_map':'27+q where q is actual authenticated full11 capture poll count','default_leaf_limit_bytes':16777216,'four_exact_observed_size_exception_limit_bytes':33554432,'capture_full11_validator_unchanged':True,'confirmer_only_one_stdout_encoding_expression_specialized':True,'inventory_and_journal_predicates_preserved_except_concrete_census':True,'same_inventory_preparation_history_bytes_for_V13_summary':True,'full_future_actual_verify_called':False,'filesystem_reader_implemented':False,'filesystem_reader_contract':ref(O/'READER_CONTRACT.md'),'actual_request_or_acceptance_issued':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
review=save(O/'final-review.json',record);read(review['path'],review['sha256'])
m=save(O/'manifest.json',{'schema':'promotion_v13_preparation_actual_verifier_source_manifest_v1','files':dict(sorted(checked.items())),'sizes':dict(sorted(sizes.items())),'file_count':len(checked),'total_bytes':sum(sizes.values()),'source_metadata_only':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
f=save(O/'freeze.json',{'schema':'promotion_v13_preparation_actual_verifier_source_freeze_v1','manifest':m,'final_review':review,'source':record['source'],'source_review_passed':True,'full_future_actual_verify_called':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
paths=sorted({str(Path(p).relative_to(R))for p in checked if Path(p).is_relative_to(O)}|{str(Path(v['path']).relative_to(R))for v in [m,f]}|{str((O/'commit-allowlist.txt').relative_to(R))})
with(O/'commit-allowlist.txt').open('x')as out:out.write('\n'.join(paths)+'\n')
print(json.dumps({'review':review,'manifest':m,'freeze':f,'source_metadata_files':len(checked),'finite_packet_files':len(paths),'full_future_actual_verify_called':False,'full_port_complete':False},sort_keys=True))
