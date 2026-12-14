import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';D=C/'evidence/persistent-string-promotion-boundary-selection-v11-draft';H=D/'capture-concrete-independent-v1';P=H/'static-peer-v1'
F={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False};pins={}
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(v):return (json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def read(p,h=None):
 p=str(p);b=Path(p).read_bytes();d=sha(b);assert h is None or d==h,(p,h,d);assert p not in pins or pins[p]==d;pins[p]=d;return b
r=json.loads(read(H/'rederivation.json','fa6e55b0a2987613af3b54b93ee95fa834b00fc88a2b0a036747cce1078d2079'))
review=json.loads(read(H/'review.json','71263820c49e48ad42c427a972a4cbe401c437a8336d7e1f37f7d7f3cf7f6132'))
assert r['check_count']==401 and r['source_review_passed']is True and r['blocking_findings']==[] and r['runtime_checked_file_count']==10
for p,h in r['offline_checked_files'].items():read(p,h)
pm=json.loads(read(P/'manifest.json','25c9db96a9e364a70dce91eff5429cc2b134056d070de292b30a8a7d799c3cec'))
read(P/'freeze.json','e3b97729b100b76cca086f1e2297c9d89b3d109e14d0015d8c30f1723a8f01fe')
for p,v in pm['analysis_files'].items():assert len(read(p,v['sha256']))==v['bytes']
pr=json.loads(read(P/'review.json','c4e08f9d288e498f3b5cbba5906ffb6814420a8383df8534bf8301f790da7190'))
assert len(pr['checks'])==151 and pr['blocking_findings']==[] and pr['operational_checked_files_proposal']==review['checked_files']
for p,v in pr['observed_offline_analysis_inputs'].items():read(p,v['sha256']if isinstance(v,dict)else v)
own=['rederive.py','rederive-v2.py','rederivation.json','review.json','rederive-tool-return-v1.json','rederive-tool-return-v2.json','ast-diagnostic-tool-return.json','REVIEW.md','seal.py']
child=['static-peer-v1/'+p for p in ['check.py','review.json','check-tool-return.json','failed-inspection-tool-return.json','README.md','manifest.json','freeze.json','seal-tool-return.json']]
allow=sorted(own+child+['manifest.json','freeze.json','commit-allowlist.txt','seal-tool-return.json'])
(H/'commit-allowlist.txt').write_text('\n'.join(str((H/p).relative_to(R))for p in allow)+'\n')
for p in own+child+['commit-allowlist.txt']:read(H/p)
m={'schema':'promotion_v13_actual_retry_capture_concrete_independent_manifest_v1','review':{'path':str(H/'review.json'),'sha256':pins[str(H/'review.json')]},'source_review_passed':True,'blocking_findings':[],'offline_checked_files':dict(sorted(pins.items())),'offline_checked_file_count':len(pins),'operational_map_count':10,'operational_map_only_in_review_checked_files':True,'offline_audit_only':True,'main_and_child_harness_failures_preserved':True,'own_packet_allowlist':[str((H/p).relative_to(R))for p in allow],**F}
b=enc(m);(H/'manifest.json').write_bytes(b)
f={'schema':'promotion_v13_actual_retry_capture_concrete_independent_freeze_v1','manifest':{'path':str(H/'manifest.json'),'sha256':sha(b)},'offline_audit_only':True,**F};z=enc(f);(H/'freeze.json').write_bytes(z)
print(json.dumps({'manifest_sha256':sha(b),'freeze_sha256':sha(z),'offline_pins':len(pins),'allowlist_paths':len(allow),**F},sort_keys=True))
