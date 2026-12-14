import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-v13-next-selection-driver-independent-v1';O=E/'persistent-string-promotion-v13-next-selection-source-v1';P=H/'static-peer-v1'
F={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False};pins={}
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(v):return (json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def read(p,h=None):
 p=str(p);assert p.startswith(str(C)+'/');b=Path(p).read_bytes();d=sha(b);assert h is None or d==h,(p,h,d);assert p not in pins or pins[p]==d;pins[p]=d;return b
r=json.loads(read(H/'review.json','499f63ada88dfb28c134c5d1a83c6b7d70a71c9102faf7a8444b5e1a50208472'))
assert r['source_review_passed']is True and r['blocking_findings']==[] and r['check_count']==405 and r['semantic_rejection_count']==46
for p,h in r['offline_checked_source_metadata'].items():read(p,h)
a=json.loads(read(O/'driver-source-manifest.json','ef279088e0558dd3166c39bf6e7cebd65c67dabf6001c075a901c8d3b6c00b8d'))
read(O/'driver-source-freeze.json','25fb58d601d9da4194880f7d5752d180772314259bf8426d4770726121c7ccaf')
assert len(a['checked_files'])==24
for p,h in a['checked_files'].items():read(p,h)
peer=json.loads(read(P/'manifest.json','9a1e0668f425151df95b3e1429face26bd429fed776ae4349184dda7db9fc19c'))
for p,v in peer['analysis_files'].items():assert len(read(p,v['sha256']))==v['bytes']
own=['check.py','review.json','tool-return.json','seal.py'];child=['static-peer-v1/'+p for p in ['analyze.py','analysis.json','analysis-tool-return.json','README.md','manifest.json','seal-tool-return.json']]
allow=sorted(own+child+['commit-allowlist.txt','manifest.json','freeze.json','seal-tool-return.json'])
(H/'commit-allowlist.txt').write_text('\n'.join(str((H/p).relative_to(R))for p in allow)+'\n')
for p in own+child+['commit-allowlist.txt']:read(H/p)
m={'schema':'promotion_v13_retry_driver_independent_offline_manifest_v1','source':r['source'],'review':{'path':str(H/'review.json'),'sha256':pins[str(H/'review.json')]},'source_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(pins.items())),'checked_file_count':len(pins),'held_driver':r['held_driver'],'offline_audit_only':True,'concrete_driver_clearance_issued':False,'own_packet_allowlist':[str((H/p).relative_to(R))for p in allow],**F}
b=enc(m);(H/'manifest.json').write_bytes(b)
f={'schema':'promotion_v13_retry_driver_independent_offline_freeze_v1','manifest':{'path':str(H/'manifest.json'),'sha256':sha(b)},'source':r['source'],'offline_audit_only':True,**F};z=enc(f);(H/'freeze.json').write_bytes(z)
print(json.dumps({'manifest_sha256':sha(b),'freeze_sha256':sha(z),'pins':len(pins),'allowlist_paths':len(allow),'source_only':True,**F},sort_keys=True))
