"""Freeze the metadata-only V9 finite binding selection, not an actual prepared result."""
import datetime,hashlib,json
from pathlib import Path
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v4')
checks=json.loads((H/'final-binding-checks.json').read_text());assert checks['all_passed']is True and checks['check_count']==19
binding=H/'boundary-bindings.draft.json';assert hashlib.sha256(binding.read_bytes()).hexdigest()=='f77f22a5a8704e08cb94147db6ff266827e0956edeef939d654d55c0e98dd284'
files={str(p):hashlib.sha256(p.read_bytes()).hexdigest()for p in sorted(H.iterdir())if p.is_file()};assert all(Path(p).name not in ('manifest.json','freeze.json')for p in files)
def save(name,value):
 p=H/name;raw=(json.dumps(value,sort_keys=True,indent=2)+'\n').encode();p.open('xb').write(raw);return {'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()}
ref={'path':str(binding),'sha256':'f77f22a5a8704e08cb94147db6ff266827e0956edeef939d654d55c0e98dd284'}
m=save('manifest.json',{'schema':'persistent_string_promotion_v9_finite_selection_manifest_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'metadata_selection_frozen_for_root_review','checked_files':files,'file_count':len(files),'binding':ref,'input_count':2988,'total_stat_bytes':1343321300,'metadata_equation_check_count':19,'actual_payload_read':False,'actual_preparation_accepted':False,'actual_dispatch_or_gate_accepted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
f=save('freeze.json',{'schema':'persistent_string_promotion_v9_finite_selection_freeze_v1','manifest':m,'binding':ref,'input_count':2988,'total_stat_bytes':1343321300,'output_generation':'/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-bindings-v9','actual_preparation_accepted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
for p,d in files.items():assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==d
print(json.dumps({'manifest':m,'freeze':f,'binding':ref,'input_count':2988,'total_stat_bytes':1343321300,'file_count':len(files),'metadata_checks':19,'no_payload_read':True,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
