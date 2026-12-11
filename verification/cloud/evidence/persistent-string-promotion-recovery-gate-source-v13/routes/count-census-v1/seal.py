from pathlib import Path
import hashlib,json
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-recovery-gate-source-v13/routes/count-census-v1')
def digest(p):
 assert p.is_file()and not p.is_symlink()and p.stat().st_size<=16*2**20
 return hashlib.sha256(p.read_bytes()).hexdigest()
def emit(name,value):
 raw=(json.dumps(value,sort_keys=True,indent=2)+'\n').encode();p=H/name
 with p.open('xb')as f:f.write(raw)
 return {'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()}
report=json.loads((H/'census.json').read_bytes())
assert report['runtime_required_count']==16806 and report['runtime_required_stat_bytes']==2136821349 and not report['physical_map_conflicts']
files={str(p):digest(p)for p in sorted(H.iterdir())if p.is_file()}
manifest=emit('manifest.json',{'schema':'promotion_v13_conservative_stat_census_manifest_v1','files':files,'native_payloads_read_or_hashed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=emit('freeze.json',{'schema':'promotion_v13_conservative_stat_census_freeze_v1','manifest':manifest,'census':{'path':str(H/'census.json'),'sha256':files[str(H/'census.json')]},'source_only_stat_metadata':True,'caps_unchanged':True,'runtime_required_count_excess':422,'conservative_count_excess':457,'conservative_byte_excess':4903220,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':manifest,'freeze':freeze,'census':{'path':str(H/'census.json'),'sha256':files[str(H/'census.json')]},'full_port_complete':False},sort_keys=True))
