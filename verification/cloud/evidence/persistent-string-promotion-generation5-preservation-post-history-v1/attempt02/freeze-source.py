"""Freeze this finite metadata packet; never dereference declared payload maps."""
import datetime,hashlib,json,stat
from pathlib import Path
A=Path(__file__).parent;H=A.parent
def raw(p):
 s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1 and p.resolve()==p
 b=p.read_bytes();a=p.lstat();assert all(getattr(s,k)==getattr(a,k)for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'))
 return b
def ref(p):return {'path':str(p),'sha256':hashlib.sha256(raw(p)).hexdigest()}
def save(p,d):
 b=(json.dumps(d,indent=2,sort_keys=True)+'\n').encode();p.open('xb').write(b);return ref(p)
validation=json.loads(raw(A/'validation.json'));assert validation['check_count']==79
for p,h in validation['checked_files'].items():assert hashlib.sha256(raw(Path(p))).hexdigest()==h
for p,d in validation['retained_metadata_copies'].items():assert hashlib.sha256(raw(Path(d['path']))).hexdigest()==d['sha256']
paths=sorted([p for p in H.iterdir()if p.is_file()]+[p for p in (H/'retained').rglob('*')if p.is_file()]+[p for p in A.rglob('*')if p.is_file()])
assert all(p.name not in ('manifest.json','freeze.json','freeze-tool-collection.json')for p in paths)
pins={str(p):ref(p)['sha256']for p in paths};assert len(pins)==len(paths)
now=datetime.datetime.now(datetime.timezone.utc).isoformat()
mref=save(A/'manifest.json',{'schema':'persistent_string_promotion_generation5_post_history_manifest_v1','recorded_utc':now,'checked_files':pins,'file_count':len(pins),'finite_metadata_inputs':validation['checked_files'],'metadata_check_count':79,'payload_input_maps_dereferenced':False,'archive_payload_read':False,'ordinary_job_added_for_metadata':False,'proof_acceptance':False,'full_port_complete':False})
fref=save(A/'freeze.json',{'schema':'persistent_string_promotion_generation5_post_history_freeze_v1','manifest':mref,'history':ref(A/'history.json'),'validation':ref(A/'validation.json'),'preservation_job_fragment':ref(A/'preservation-job-fragment.json'),'integration_contract':ref(A/'integration-contract.json'),'leader_count':467,'control_count':42,'actual_metadata_checks':79,'original_failed_attempt_retained':True,'original_failed_attempt_tool_return_available':False,'future_admission_anchor_finalized':False,'fresh_current_absence_observed':False,'whole_generation_preservation_accepted':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':mref,'freeze':fref,'file_count':len(pins),'leaders':467,'controls':42,'full_port_complete':False},sort_keys=True))
