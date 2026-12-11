from pathlib import Path
import datetime,hashlib,json,stat
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';O=Path(__file__).parent
F={'actual_prepare_executed':False,'current_process_absence_observed':False,'execution_authorization':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
def sha(b):return hashlib.sha256(b).hexdigest()
def ref(p,h):return {'path':str(p),'sha256':h}
def read(p):
 p=Path(p);a=p.lstat();assert stat.S_ISREG(a.st_mode)and a.st_nlink==1 and a.st_size<=16*2**20 and p.resolve()==p
 b=p.read_bytes();z=p.lstat();assert(a.st_ino,a.st_size,a.st_mtime_ns,a.st_ctime_ns)==(z.st_ino,z.st_size,z.st_mtime_ns,z.st_ctime_ns)
 return b
review_path=C/'persistent-string-promotion-boundary-selection-independent-review-v9.json';raw=read(review_path);assert sha(raw)=='239edb4be3f6c0999fa56168790bde14d441f161696e7a2703e30878804c6ed5';review=json.loads(raw)
assert review['metadata_review_passed']is True and review['blocking_findings']==[]
for path,h in review['checked_files'].items():assert sha(read(path))==h
files={str(p):sha(read(p))for p in sorted(O.iterdir())if p.is_file()};files[str(review_path)]=sha(raw)
def save(name,value):
 b=(json.dumps(value,indent=2,sort_keys=True)+'\n').encode();assert len(b)<=16*2**20
 p=O/name
 with p.open('xb')as f:f.write(b)
 return ref(p,sha(b))
manifest=save('manifest.json',{'schema':'persistent_string_promotion_selection_v9_independent_manifest_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'review':ref(review_path,sha(raw)),'files':files,'file_count':len(files),'review_checked_files_rehashed':len(review['checked_files']),'checked_source_metadata_files':review['checked_files'],'includes_prior_preflight_and_refused_relative_input_call':True,**F})
freeze=save('freeze.json',{'schema':'persistent_string_promotion_selection_v9_independent_freeze_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'manifest':manifest,'review':ref(review_path,sha(raw)),'metadata_review_passed':True,'file_count':len(files),'checked_source_metadata_count':len(review['checked_files']),'trailing_freeze_tool_return_outside_manifest':str(O/'freeze-tool-return.json'),'no_further_review_packet_mutation_planned':True,**F})
print(json.dumps({'manifest':manifest,'freeze':freeze,'review':ref(review_path,sha(raw)),'files':len(files),'rehash_metadata_files':len(review['checked_files']),'all_runtime_proof_authority_false':True},sort_keys=True))
