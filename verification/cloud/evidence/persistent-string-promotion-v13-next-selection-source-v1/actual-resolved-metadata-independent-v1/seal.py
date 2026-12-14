"""Seal this finite metadata-only review without touching actual targets."""
import hashlib,json
from pathlib import Path
P=Path(__file__).parent
names=['README.md','review.py','review.json','start-tool-return.json','terminal-tool-return.json','seal.py']
false={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
def ref(p):
 b=p.read_bytes();return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def put(name,obj):
 b=(json.dumps(obj,sort_keys=True,indent=2)+'\n').encode()
 with(P/name).open('xb')as f:f.write(b)
 return ref(P/name)
review=json.loads((P/'review.json').read_bytes());pins=dict(review['checked_files'])
for name in names:
 d=ref(P/name);pins[d['path']]=d['sha256']
m=put('source-manifest.json',{'schema':'promotion_v13_actual_resolved_metadata_independent_manifest_v1','checked_files':dict(sorted(pins.items())),'own_packet_allowlist':names+['source-manifest.json','freeze.json','seal-tool-return.json'],'actual_resolved_metadata_validation_passed':True,'source_metadata_only':True,'selected_payloads_read_or_statted':False,**false})
f=put('freeze.json',{'schema':'promotion_v13_actual_resolved_metadata_independent_freeze_v1','manifest':m,'review':ref(P/'review.json'),'checks':review['check_count'],'actual_resolved_metadata_validation_passed':True,'runtime_admission':False,'no_actual_target_writes':True,**false})
print(json.dumps({'manifest':m,'freeze':f,'pins':len(pins),**false},sort_keys=True))
