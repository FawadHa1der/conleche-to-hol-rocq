"""Seal finite independent source and actual metadata-resolution evidence."""
import hashlib,json
from pathlib import Path
P=Path(__file__).parent
names=['README.md','preflight.py','preflight.json','preflight-tool-return.json','probe02.py','probe02.json','probe02-tool-return.json','test_template.py','test03.py','review.json','test03-start-tool-return.json','test03-terminal-tool-return.json','resolve_actual.py','actual-resolution-attempt01-tool-return.json','author_test04.py','test04.py','review-v2.json','test04-start-tool-return.json','test04-terminal-tool-return.json','resolve_actual_v2.py','actual-resolution-review-v2.json','actual-resolution04-tool-return.json','seal.py']
F={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
def ref(p):
 b=p.read_bytes();return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def put(name,obj):
 b=(json.dumps(obj,sort_keys=True,indent=2)+'\n').encode()
 with(P/name).open('xb')as f:f.write(b)
 return ref(P/name)
pins={}
for name in ['preflight.json','probe02.json','review.json','review-v2.json','actual-resolution-review-v2.json']:
 for p,h in json.loads((P/name).read_bytes())['checked_files'].items():
  assert p not in pins or pins[p]==h;pins[p]=h
for name in names:
 r=ref(P/name);assert r['path']not in pins or pins[r['path']]==r['sha256'];pins[r['path']]=r['sha256']
m=put('source-manifest.json',{'schema':'promotion_v13_retry_issuer_independent_source_manifest_v1','checked_files':dict(sorted(pins.items())),'own_packet_allowlist':names+['source-manifest.json','freeze.json','seal-tool-return.json'],'selected_source_review':'review-v2.json','selected_actual_metadata_resolution':'actual-resolution-review-v2.json','both_prior_findings_and_original_returns_preserved':True,'issuer_imported_or_executed':False,'actual_target_writes':False,**F})
f=put('freeze.json',{'schema':'promotion_v13_retry_issuer_independent_source_freeze_v1','manifest':m,'source_review':ref(P/'review-v2.json'),'actual_metadata_resolution':ref(P/'actual-resolution-review-v2.json'),'selected_source':ref(P.parent/'issuer-retarget-source-v1/build.draft04.py'),'source_checks':109,'semantic_rejections':72,'actual_resolution_checks':16,'actual_root_clearance_resolution_passed':True,'issuer_imported_or_executed':False,'actual_request_issued':False,'runtime_admission':False,**F})
print(json.dumps({'manifest':m,'freeze':f,'pins':len(pins),**F},sort_keys=True))
