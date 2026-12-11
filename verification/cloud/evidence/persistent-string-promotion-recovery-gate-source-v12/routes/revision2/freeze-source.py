"""Seal narrow raw-evidence closure successor; preserve predecessor packet."""
import hashlib,json
from pathlib import Path
H=Path(__file__).resolve().parent;P=H.parent
def descriptor(p):
 b=p.read_bytes();assert len(b)<=16*1024**2;return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def save(name,value):
 with(H/name).open('x')as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')
 return descriptor(H/name)
def main():
 old=json.loads((P/'source-manifest.json').read_text());assert descriptor(P/'source-manifest.json')['sha256']=='357f94ed66b125ca9143b4fe8bd8a4836734fc73bcfa408dec568be24ef8060c'
 files=dict(old['files'])
 for path,record in files.items():assert descriptor(Path(path))==record
 for p in (P/'source-manifest.json',P/'source-freeze.json',P/'freeze-dispatch.json'):files[str(p)]=descriptor(p)
 for p in sorted(H.iterdir()):
  if p.is_file():files[str(p)]=descriptor(p)
 checks=json.loads((H/'source-checks.json').read_text())
 for path,sha in checks['checked_source_and_retained_json'].items():
  r=descriptor(Path(path));assert r['sha256']==sha;files[path]=r
 candidate=descriptor(H/'recovery_operational_v12.draft.py');assert candidate['sha256']==checks['candidate_sha256']
 manifest=save('source-manifest.json',{'schema':'persistent_string_promotion_v12_raw_closure_source_manifest_v1','candidate':candidate,'predecessor_manifest':descriptor(P/'source-manifest.json'),'predecessor_freeze':descriptor(P/'source-freeze.json'),'files':files,'file_count':len(files),'finite_bytes':sum(r['bytes']for r in files.values()),'predecessor_checks':208,'targeted_checks':checks['checks_passed'],'fictional_payload_readers_only':True,'source_only':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
 freeze=save('source-freeze.json',{'schema':'persistent_string_promotion_v12_raw_closure_source_freeze_v1','manifest':manifest,'candidate':candidate,'immutable_source_packet':True,'source_only':True,'actual_runtime_admission_performed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
 print(json.dumps({'candidate':candidate,'manifest':manifest,'freeze':freeze,'file_count':len(files),'checks':208+checks['checks_passed'],'full_port_complete':False}))
if __name__=='__main__':main()
