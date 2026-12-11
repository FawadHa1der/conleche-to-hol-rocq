from pathlib import Path
import hashlib,json
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/stream-verifier')
def digest(p):
 assert p.is_file()and not p.is_symlink()and p.stat().st_size<=16*2**20
 return hashlib.sha256(p.read_bytes()).hexdigest()
def emit(name,value):
 raw=(json.dumps(value,sort_keys=True,indent=2)+'\n').encode();p=H/name
 with p.open('xb')as f:f.write(raw)
 return {'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()}
report=json.loads((H/'source-checks-final.json').read_bytes())
assert report['checks_passed']==69 and digest(H/'stream_verifier.py')=='4885f3d5528ffae7a1d2df19ec4b14270977c63fe1e24911ee72ba8f35127f48'
files={str(p):digest(p)for p in sorted(H.iterdir())if p.is_file()}
manifest=emit('manifest.json',{'schema':'promotion_pure_stream_archive_verifier_source_manifest_v1','selected_source':report['source'],'files':files,'checks_passed':69,'actual_archive_decoded':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=emit('freeze.json',{'schema':'promotion_pure_stream_archive_verifier_source_freeze_v1','manifest':manifest,'selected_source':report['source'],'checks_passed':69,'actual_archive_decoded':False,'no_runtime_authority':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':manifest,'freeze':freeze,'source':report['source'],'checks_passed':69,'full_port_complete':False},sort_keys=True))
