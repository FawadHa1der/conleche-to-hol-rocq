import hashlib,json,stat,datetime
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';H=C/'evidence/persistent-string-promotion-launch-source-v8'
files={}
def read(p,d=None):
 p=Path(p);s=p.lstat();assert p.is_relative_to(R)and p.resolve(strict=True)==p and stat.S_ISREG(s.st_mode)and s.st_size<=16*2**20;b=p.read_bytes();h=hashlib.sha256(b).hexdigest();assert len(b)==s.st_size
 if d is not None:assert h==d,(p,h,d)
 files[str(p)]={'path':str(p),'sha256':h,'bytes':len(b)};return b
def save(name,v):
 b=(json.dumps(v,sort_keys=True,indent=2)+'\n').encode()
 with(H/name).open('xb')as f:f.write(b)
 return {'path':str(H/name),'sha256':hashlib.sha256(b).hexdigest()}
report=json.loads(read(H/'source-derivation.json'));assert report['checks_passed']is True
for p,d in report['checked_files'].items():read(p,d)
for p in sorted(H.iterdir()):
 if p.is_file():read(p)
for name in ['persistent-string-promotion-linux-dependencies-v8.json','persistent-string-promotion-linux-source-pins-v8.json','persistent-string-promotion-launch-candidate-v8.json']:read(C/name)
candidate=json.loads(read(C/'persistent-string-promotion-launch-candidate-v8.json','5c01f09e1a6e11931e67ee7fe826d4034ab3117aa3b4d54bd9eb629306b85e0b'))
assert candidate['current_canonical_matches_candidate_pins']is False and candidate['ready']is False and len(candidate['actual_anchors'])==11 and all(v is None for v in candidate['actual_anchors'].values())
manifest=save('manifest.json',{'schema':'persistent_string_promotion_v8_inert_source_packet_manifest_v1','files':files,'file_count':len(files),'source_only':True,'canonical_source_modified':False,'native_payloads_read':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=save('freeze.json',{'schema':'persistent_string_promotion_v8_inert_source_packet_freeze_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'manifest':manifest,'source_candidate':{'path':str(C/'persistent-string-promotion-launch-candidate-v8.json'),'sha256':files[str(C/'persistent-string-promotion-launch-candidate-v8.json')]['sha256']},'source_modules':694,'import_edges':6675,'targets':8,'expected_reuse':577,'expected_fresh':117,'author_conservation_checks':len(report['checks']),'actual_anchors_all_null':True,'whole_v7_preservation_pending':True,'root_canonical_promotion_pending':True,'independent_source_comparison_pending':True,'ready':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':manifest,'freeze':freeze,'files':len(files),'checks':len(report['checks']),'full_port_complete':False},sort_keys=True))
