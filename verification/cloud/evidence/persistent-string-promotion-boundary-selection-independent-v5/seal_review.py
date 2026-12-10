"""Seal the metadata-only V5 selection review without reading any selected payload."""
import datetime,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=Path(__file__).parent
def sha(b):return hashlib.sha256(b).hexdigest()
def ident(s):return tuple(getattr(s,'st_'+k)for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns'))
def raw(p,h=None):
 p=Path(p);assert (p.is_relative_to(C)and p.suffix in ('.json','.py'))or(p.name=='receipt.json'and str(p).startswith('/workspace/.proof-native/'))
 s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=64*2**20 and p.resolve(strict=True)==p
 b=p.read_bytes();assert ident(s)==ident(p.lstat())
 if h is not None:assert sha(b)==h,str(p)
 return b
def save(p,o):
 b=(json.dumps(o,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':sha(b)}
dpath=H/'review-details.json';dh='6c59defcf97ca09a38eaceba30a55e10f994dc85e7446055881ef56d99508c90';d=json.loads(raw(dpath,dh))
assert d['metadata_review_passed']is True and d['blocking_findings']==[]and d['input_count']==4282 and d['total_stat_bytes']==1432216344 and d['check_count']==27
assert d['current_selected_payload_bytes_or_physical_identity_verified']is False and d['actual_prepare_called']is False
checked=dict(d['checked_files'])
for p,h in checked.items():raw(p,h)
names=('review-details.json','expected-history.json','expected-history-tool-collection.json','history-order-finding.json','review_selection.py','review_selection.attempt01.py','review_selection.attempt02.py','review-attempt01-tool-collection.json','review-attempt02-tool-collection.json','review-attempt01-correction.json','review-attempt02-correction.json','review-tool-collection.json','seal_review.py')
for n in names:p=H/n;checked[str(p)]=sha(raw(p))
now=datetime.datetime.now(datetime.timezone.utc).isoformat();detail={'path':str(dpath),'sha256':dh}
manifest=save(H/'manifest.json',{'schema':'persistent_string_promotion_boundary_selection_independent_manifest_v5','recorded_utc':now,'checked_files':checked,'checked_files_scope':d['checked_files_scope'],'binding':d['binding'],'details':detail,'proof_acceptance':False,'full_port_complete':False})
freeze=save(H/'freeze.json',{'schema':'persistent_string_promotion_boundary_selection_independent_freeze_v5','recorded_utc':now,'manifest':manifest,'details':detail,'binding':d['binding'],'proof_acceptance':False,'full_port_complete':False})
checked[manifest['path']]=manifest['sha256'];checked[freeze['path']]=freeze['sha256']
review={'schema':'persistent_string_promotion_boundary_selection_independent_review_v5','reviewer':'v8_binder_resume','recorded_utc':now,'binding':d['binding'],'metadata_review_passed':True,'blocking_findings':[],'input_count':4282,'total_stat_bytes':1432216344,'checked_files':checked,'checked_files_scope':d['checked_files_scope'],'details':detail,'history_order_corrected':True,'new_receipts':115,'leaders':351,'controls':33,'actual_prepare_executed':False,'payload_hashes_or_current_absence_verified':False,'proof_acceptance':False,'full_port_complete':False}
report=save(C/'persistent-string-promotion-boundary-selection-independent-review-v5.json',review)
print(json.dumps({'report':report,'manifest':manifest,'freeze':freeze,'checked_files':len(checked),'all_passed':True},sort_keys=True))
