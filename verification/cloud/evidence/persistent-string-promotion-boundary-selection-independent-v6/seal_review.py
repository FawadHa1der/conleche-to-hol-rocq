"""Seal the fixed retry selection metadata review without reading selected payloads."""
import datetime,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=Path(__file__).parent
def sha(b):return hashlib.sha256(b).hexdigest()
def identity(s):return tuple(getattr(s,'st_'+k)for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns'))
def raw(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.suffix in ('.json','.jsonl','.py','.md','.txt')
 s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=64*2**20 and p.resolve(strict=True)==p
 b=p.read_bytes();assert identity(s)==identity(p.lstat())
 if h is not None:assert sha(b)==h,str(p)
 return b
def save(p,o):
 b=(json.dumps(o,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':sha(b)}
dp=H/'review-details.json';dh='6e9e4f2788c67a96ddc42fa743a20d04a874275ea313018d70cac5f712371e91';d=json.loads(raw(dp,dh))
assert d['metadata_review_passed']is True and d['blocking_findings']==[]and d['check_count']==26 and d['input_count']==4406 and d['total_stat_bytes']==1447178310
assert d['selected_payload_bytes_or_current_physical_identities_reverified']is False and d['actual_prepare_executed']is False
checked=dict(d['checked_files'])
for p,h in checked.items():raw(p,h)
for name in ('review-details.json','required-failure-controls.json','preliminary-tool-collection.json','review_selection.py','review-tool-collection.json','metadata-inspection-note.json','seal_review.py'):
 p=H/name;checked[str(p)]=sha(raw(p))
now=datetime.datetime.now(datetime.timezone.utc).isoformat();detail={'path':str(dp),'sha256':dh}
manifest=save(H/'manifest.json',{'schema':'persistent_string_promotion_boundary_selection_independent_manifest_v6','recorded_utc':now,'checked_files':checked,'checked_files_scope':d['checked_files_scope'],'binding':d['binding'],'details':detail,'proof_acceptance':False,'full_port_complete':False})
freeze=save(H/'freeze.json',{'schema':'persistent_string_promotion_boundary_selection_independent_freeze_v6','recorded_utc':now,'manifest':manifest,'details':detail,'binding':d['binding'],'proof_acceptance':False,'full_port_complete':False})
checked[manifest['path']]=manifest['sha256'];checked[freeze['path']]=freeze['sha256']
report=save(C/'persistent-string-promotion-boundary-selection-independent-review-v6.json',{'schema':'persistent_string_promotion_boundary_selection_independent_review_v6','reviewer':'v8_binder_resume','recorded_utc':now,'binding':d['binding'],'metadata_review_passed':True,'blocking_findings':[],'input_count':4406,'added_input_count':124,'total_stat_bytes':1447178310,'checked_files':checked,'checked_files_scope':d['checked_files_scope'],'details':detail,'all4282_prior_pins_unchanged':True,'ordinary_jobs':5,'leaders':351,'controls':33,'failed_capture_added_as_ordinary_job':False,'actual_prepare_executed':False,'payload_hashes_or_current_absence_verified':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'all_passed':True,'report':report,'manifest':manifest,'freeze':freeze,'checked_files':len(checked)},sort_keys=True))
