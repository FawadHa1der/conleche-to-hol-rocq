from pathlib import Path
import hashlib,json
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/stream-verifier/source-budget-review-v1')
def digest(p):
 assert p.is_file()and not p.is_symlink()and p.stat().st_size<=16*2**20
 return hashlib.sha256(p.read_bytes()).hexdigest()
def emit(name,value):
 raw=(json.dumps(value,sort_keys=True,indent=2)+'\n').encode();p=H/name
 with p.open('xb')as f:f.write(raw)
 return {'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()}
files={str(p):digest(p)for p in sorted(H.iterdir())if p.is_file()}
manifest=emit('manifest.json',{'schema':'promotion_provider_source_budget_advice_manifest_v1','files':files,'source_clearance_granted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=emit('freeze.json',{'schema':'promotion_provider_source_budget_advice_freeze_v1','manifest':manifest,'advice':{'path':str(H/'advice.json'),'sha256':files[str(H/'advice.json')]},'provider_mutated':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':manifest,'freeze':freeze,'advice':{'path':str(H/'advice.json'),'sha256':files[str(H/'advice.json')]},'full_port_complete':False},sort_keys=True))
