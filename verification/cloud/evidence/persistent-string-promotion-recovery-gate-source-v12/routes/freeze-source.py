"""Seal finite owned V12 source files and explicitly inspected source/JSON pins."""
import hashlib,json
from pathlib import Path
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-recovery-gate-source-v12/routes')
def data(p):
 b=p.read_bytes();assert len(b)<=16*1024**2;return b
def ref(p):
 b=data(p);return{'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def save(name,value):
 b=(json.dumps(value,indent=2,sort_keys=True)+'\n').encode()
 with(H/name).open('xb')as f:f.write(b)
 return {'path':str(H/name),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def main():
 files={}
 for p in sorted(H.rglob('*')):
  if p.is_file():files[str(p)]=ref(p)
 for name,field in [('derivation.json','checked_source_and_metadata'),('metadata-interface-checks.json','checked_source_and_retained_json')]:
  for path,sha in json.loads(data(H/name))[field].items():
   record=ref(Path(path));assert record['sha256']==sha;files[path]=record
 candidate=ref(H/'recovery_operational_v12.draft.py');checks=json.loads(data(H/'source-checks.json'));metadata=json.loads(data(H/'metadata-interface-checks.json'))
 assert checks['candidate_sha256']==metadata['candidate_sha256']==candidate['sha256']
 manifest=save('source-manifest.json',{'schema':'persistent_string_promotion_v12_route_source_manifest_v1','candidate':candidate,
  'files':files,'file_count':len(files),'finite_bytes':sum(v['bytes']for v in files.values()),'source_checks':checks['checks_passed'],
  'retained_json_interface_checks':metadata['checks_passed'],'count_ceiling':16384,'per_leaf_byte_cap':256*2**20,'total_byte_cap':2*2**30,
  'frozen_prior_drafts_preserved':True,'runtime_payloads_read_or_hashed':False,'fictional_payload_readers_used_in_interface_fixtures':True,
  'source_only':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
 freeze=save('source-freeze.json',{'schema':'persistent_string_promotion_v12_route_source_freeze_v1','manifest':manifest,'candidate':candidate,
  'immutable_source_packet':True,'source_only':True,'actual_runtime_admission_performed':False,'execution_authorization':False,
  'proof_acceptance':False,'full_port_complete':False})
 print(json.dumps({'candidate':candidate,'manifest':manifest,'freeze':freeze,'file_count':len(files),'checks':checks['checks_passed']+metadata['checks_passed'],'full_port_complete':False}))
if __name__=='__main__':main()
