"""Seal only the finite offline source review; no output/consumer activation."""
import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
HERE=E/'persistent-string-promotion-v13-next-selection-independent-v1'
AUTHOR=E/'persistent-string-promotion-v13-next-selection-source-v1'
PEER=HERE/'static-map-peer-v1'
FALSE={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
pins={}
def sha(raw):return hashlib.sha256(raw).hexdigest()
def enc(v):return (json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def read(path,expected=None):
 p=str(path);assert p.startswith(str(C)+'/')
 raw=Path(p).read_bytes();h=sha(raw)
 assert expected is None or h==expected,(p,h,expected)
 assert p not in pins or pins[p]==h
 pins[p]=h;return raw
review=json.loads(read(HERE/'review-static.json','c00b9af380883cfd02a6e945fd1dce81e9d241b0f57883e18887a4a85b94fe37'))
assert review['source_review_passed']is True and review['blocking_findings']==[] and review['check_count']==381 and review['semantic_rejection_count']==61
for p,h in review['offline_checked_source_metadata'].items():read(p,h)
author=json.loads(read(AUTHOR/'static-source-manifest.json','ee40f1d10a5864a71308f2fe0f511658ccd22bbe2a926114d6e94d6d1b92b02e'))
read(AUTHOR/'static-source-freeze.json','a33a6844b7ac9100d489e1825d6aad0cfa6447f3e45ed60f50027b2dcfc3db5c')
assert len(author['checked_files'])==17 and author['selected_source']==review['source']
for p,h in author['checked_files'].items():read(p,h)
peer=json.loads(read(PEER/'manifest.json','ef258961fdd0da67f48e38e1870121c9c553025db33d75cce3a50d4bf4128098'))
read(PEER/'freeze.json','8e15e021c3a58f0db3cc949e92b53979a29bba281f4406ef61a66c63bbd1ec0e')
for p,v in peer['analysis_files'].items():assert len(read(p,v['sha256']))==v['bytes']
assert peer['selected_source']==review['source'] and peer['concrete_planner_clearance_issued']is False
own=['check-static.py','review-static.json','tool-start.json','tool-terminal.json','README.md','seal.py']
child=['static-map-peer-v1/'+x for x in ['analyze.py','analysis.json','analysis-tool-return.json','REPORT.md','manifest.json','freeze.json','seal-tool-return.json']]
allow=sorted(own+child+['manifest.json','freeze.json','commit-allowlist.txt','seal-tool-return.json'])
allow_raw=('\n'.join(str((HERE/p).relative_to(R)) for p in allow)+'\n').encode()
(HERE/'commit-allowlist.txt').write_bytes(allow_raw)
for name in own+child+['commit-allowlist.txt']:read(HERE/name)
manifest={'schema':'promotion_v13_retry_static_independent_offline_manifest_v1','source':review['source'],'review':{'path':str(HERE/'review-static.json'),'sha256':pins[str(HERE/'review-static.json')]},'source_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(pins.items())),'checked_file_count':len(pins),'own_packet_allowlist':[str((HERE/p).relative_to(R))for p in allow],'offline_audit_only':True,'concrete_planner_clearance_issued':False,'held_output_descriptors':review['held_output_descriptors'],'initial_SC_and_later_U_K_R_authority_issued':False,**FALSE}
raw=enc(manifest);(HERE/'manifest.json').write_bytes(raw)
freeze={'schema':'promotion_v13_retry_static_independent_offline_freeze_v1','manifest':{'path':str(HERE/'manifest.json'),'sha256':sha(raw)},'source':review['source'],'offline_audit_only':True,'concrete_planner_clearance_issued':False,**FALSE}
fraw=enc(freeze);(HERE/'freeze.json').write_bytes(fraw)
print(json.dumps({'manifest_sha256':sha(raw),'freeze_sha256':sha(fraw),'pins':len(pins),'allowlist_paths':len(allow),'source_only':True,**FALSE},sort_keys=True))
