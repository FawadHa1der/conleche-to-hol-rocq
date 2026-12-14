"""Seal finite held capture parameters; no source generation or target write."""
import hashlib,json
from pathlib import Path
O=Path(__file__).parent.resolve()
def put(name,obj):
 b=(json.dumps(obj,indent=2,sort_keys=True)+'\n').encode();p=O/name
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
names=['parameters.json','metadata.json','enumeration.json','tool-return.json','README.md','seal.py']
pins={str(O/name):hashlib.sha256((O/name).read_bytes()).hexdigest()for name in names}
report=json.loads((O/'enumeration.json').read_bytes());mapping=json.loads((O/'metadata.json').read_bytes())
assert mapping['file_count']==len(mapping['input_refs'])==45 and mapping['metadata_bytes']==18019184
for p,h in report['checked_metadata'].items():assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==h;pins[p]=h
for p in [O.parent/'prepare_actual_capture_packet.py',O.parent/'build.draft03.py']:pins[str(p)]=hashlib.sha256(p.read_bytes()).hexdigest()
manifest=put('manifest.json',{'schema':'promotion_v13_retry_actual_capture_packet_held_manifest_v1','checked_files':dict(sorted(pins.items())),'own_packet_allowlist':names,'source_builder_and_capture_not_called':True,'actual_target_writes':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=put('freeze.json',{'schema':'promotion_v13_retry_actual_capture_packet_held_freeze_v1','manifest':manifest,'manifest_pin_count':len(pins),'source_only':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':manifest,'freeze':freeze,'pins':len(pins),'actual_target_writes':False},sort_keys=True))
