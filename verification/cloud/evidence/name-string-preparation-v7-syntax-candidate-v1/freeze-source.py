from pathlib import Path
import hashlib,json,datetime
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/name-string-preparation-v7-syntax-candidate-v1')
def save(name,v):
 b=(json.dumps(v,sort_keys=True,indent=2)+'\n').encode()
 with(H/name).open('xb')as f:f.write(b)
 return {'path':str(H/name),'sha256':hashlib.sha256(b).hexdigest()}
files={}
for p in sorted(H.iterdir()):
 assert p.is_file()and not p.is_symlink();b=p.read_bytes();files[str(p)]={'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
source=files[str(H/'AguaLArenaNameStringPromotionPreparation.v')];assert source['sha256']=='ce2fa82a44048cf90fb3a6ce463321bcea5db737f8f5c8d7e570c7a67afae4d7'
manifest=save('manifest.json',{'schema':'name_string_preparation_v7_syntax_candidate_source_manifest_v1','files':files,'file_count':len(files),'proof_acceptance':False,'full_port_complete':False})
freeze=save('freeze.json',{'schema':'name_string_preparation_v7_syntax_candidate_source_freeze_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'candidate':source,'manifest':manifest,'only_change':'one closing square bracket before line121 terminal period','static_conservation_passed':True,'independent_review_pending':True,'compiler_checked':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':manifest,'freeze':freeze,'candidate':source,'files':len(files),'full_port_complete':False},sort_keys=True))
