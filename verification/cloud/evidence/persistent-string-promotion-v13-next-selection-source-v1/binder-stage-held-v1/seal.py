"""Seal the finite held parameter/enumeration packet, with no generation."""
import hashlib,json
from pathlib import Path
O=Path(__file__).parent.resolve()
def put(name,obj):
 b=(json.dumps(obj,indent=2,sort_keys=True)+'\n').encode();p=O/name
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
names=['binder-source-parameters.json','binder-source-metadata.json','binding-parameters.pending.json','binding-records-metadata.json','enumeration.json','tool-return.json','seal.py']
pins={str(O/name):hashlib.sha256((O/name).read_bytes()).hexdigest()for name in names}
report=json.loads((O/'enumeration.json').read_bytes());pending=json.loads((O/'binding-parameters.pending.json').read_bytes())
assert pending['recorded_utc']is pending['root_confirms_complete_serial_history']is None
for p,h in report['checked_metadata'].items():assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==h;pins[p]=h
for p in [O.parent/'prepare_actual_binder_stage.py',O.parent/'build.draft03.py']:pins[str(p)]=hashlib.sha256(p.read_bytes()).hexdigest()
manifest=put('manifest.json',{'schema':'promotion_v13_retry_actual_binder_stage_held_manifest_v1','checked_files':dict(sorted(pins.items())),'own_packet_allowlist':names,'root_issuance_fields_unset':True,'source_builder_and_records_builder_not_called':True,'actual_target_writes':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=put('freeze.json',{'schema':'promotion_v13_retry_actual_binder_stage_held_freeze_v1','manifest':manifest,'manifest_pin_count':len(pins),'source_only':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':manifest,'freeze':freeze,'pins':len(pins),'actual_target_writes':False},sort_keys=True))
