"""Freeze finite source-only phase packets; no payload or operational action."""
import datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';D=Path(__file__).parent
def raw(p):
 p=Path(p);assert p.is_relative_to(C)and not p.is_symlink()
 b=p.read_bytes();assert len(b)<=32*2**20;return b
def sha(p):return hashlib.sha256(raw(p)).hexdigest()
def doc(p,h=None):
 b=raw(p);assert h is None or hashlib.sha256(b).hexdigest()==h
 return json.loads(b)
def save(p,v):
 with p.open('x')as f:json.dump(v,f,indent=2,sort_keys=True);f.write('\n')
own=['README.md','phase_arithmetic.py','test_arithmetic.py','arithmetic-tool-return.json','review_contract.py','review_contract_v2.py','contract-attempt01-tool-return.json','contract-final-tool-return.json','phase-ledger.json','review.json','review_metadata.py','metadata-post-ledger.json','metadata-tool-return.json','seal.py']
serializer=['serializer_lengths.py','test_serializer_lengths.py','test-tool-return.json','README.md']
selected={str(D/name)for name in own}|{str(D/'serializer-forecast-source-v1'/name)for name in serializer}
for name,expected in [('raw-lifetimes-v1','82b490e45d680422357019ece18eb93a94b08bc121ff1d5358233e40bfa54443'),('arithmetic-independent-v1','f10b27ef4c81aac999a6f186c93558eb017ac5cb416c7e24d1b9773d385fe9aa')]:
 sub=D/name;manifest=doc(sub/'manifest.json',expected)
 for p,h in manifest['files'].items():assert sha(p)==h
 for rel in (sub/'commit-allowlist.txt').read_text().splitlines():
  p=R/rel;assert p.is_relative_to(sub);selected.add(str(p))
selected={p:sha(p)for p in sorted(selected)}
review=doc(D/'review.json','591444150621a901bc993a7036ac8b1c4481e69eba226c659b199187ec524cd4')
metadata=doc(D/'metadata-post-ledger.json','13b7d6f46f4824bddf16b9700ddf01daddba3b8296abd848f319727eba2c8e12')
child=doc(D/'raw-lifetimes-v1/review.json','7529eedead3b2d9b3aeb1f28fb927d10841314d8af9f00f83e0254e63bd08666')
for report in (review,metadata,child):
 for p,h in report['checked_files'].items():
  assert sha(p)==h and (p not in selected or selected[p]==h);selected[p]=h
 assert report['execution_authorization']is report['proof_acceptance']is report['full_port_complete']is False
sources={
 E if False else str(C/'evidence/persistent-string-promotion-final-boundary-review-source-v5/canonical_capture.py'):'7453207d8d8939fd809dc0347963d9734e153dae2edabb8ecc4769aee51c51c4',
 str(C/'evidence/persistent-string-promotion-targeted-compact-metadata-source-v1/compact_metadata.py'):'fbe5fc8b5773b8f89df1565cdc5199b3713ad966f3879eb7805bbda7e77d1962'}
for p,h in sources.items():assert sha(p)==h;selected[p]=h
manifest={'schema':'promotion_v13_source_phase_independent_manifest_v1','files':dict(sorted(selected.items())),'file_count':len(selected),'aggregate_source_metadata_bytes':sum(len(raw(p))for p in selected),'actual_selected_payload_contents_read':False,'final_phase_budget_admitted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(D/'manifest.json',manifest)
freeze={'schema':'promotion_v13_source_phase_independent_freeze_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'manifest':{'path':str(D/'manifest.json'),'sha256':sha(D/'manifest.json')},'selected_role_contract_review':{'path':str(D/'review.json'),'sha256':sha(D/'review.json')},'metadata_phase_supplement':{'path':str(D/'metadata-post-ledger.json'),'sha256':sha(D/'metadata-post-ledger.json')},'source_checks_passed':True,'complete_current_phase_feasibility_proved':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(D/'freeze.json',freeze)
commit={str(Path(p).relative_to(R))for p in selected if Path(p).is_relative_to(D)}
commit.update(str((D/name).relative_to(R))for name in ['manifest.json','freeze.json','seal-tool-return.json','commit-allowlist.txt'])
with (D/'commit-allowlist.txt').open('x')as f:f.write('\n'.join(sorted(commit))+'\n')
print(json.dumps({'manifest_sha256':sha(D/'manifest.json'),'freeze_sha256':sha(D/'freeze.json'),'source_metadata_files':len(selected),'commit_files':len(commit),'commit_allowlist_sha256':sha(D/'commit-allowlist.txt'),'phase_admission':False,'full_port_complete':False},sort_keys=True))
