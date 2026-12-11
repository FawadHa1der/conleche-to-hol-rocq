"""Seal source component only; final runtime candidate paths remain unused."""
from pathlib import Path
import datetime,hashlib,json,stat
H=Path(__file__).parent;E=H.parent
F={'actual_capsule_or_request_created':False,'current_process_absence_observed':False,'actual_runtime_operations':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
def sha(b):return hashlib.sha256(b).hexdigest()
def ref(p,h):return {'path':str(p),'sha256':h}
def read(p):
 s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1 and p.resolve()==p and s.st_size<=16*2**20
 b=p.read_bytes();z=p.lstat();assert(s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)==(z.st_ino,z.st_size,z.st_mtime_ns,z.st_ctime_ns);return b
assert sha(read(H/'adapt.py'))=='35d893b777421c03ac86171ec14a2c84cd0a4b63ed8ce2aebaba57e886cc2134'
params=json.loads(read(H/'PARAMETERS.pending.json'));assert[k for k,v in params['descriptors'].items()if v['sha256']is None]==['boundary_source_root_review']
for name in ('issue-capsule.candidate.py','confirm-boundary.candidate.py','source-generation.json','manifest.json','freeze.json'):
 assert not(H/name).exists()and not(H/name).is_symlink()
fixtures=json.loads(read(H/'pure-fixture-results.json'));assert(fixtures['total'],fixtures['positive'],fixtures['refusal'])==(79,27,52)
files={str(p):sha(read(p))for p in sorted(H.iterdir())if p.is_file()};baselines={}
for name,h in {'issue-capsule.py':'68943a9bfdc26e3905b486807c6ec5878e0da024bdb4efd8ef140bdbf9fb2536','confirm-boundary.py':'190e557617265527886b33d9cbb93a8a1cb075010fcb44828224a098209119c7'}.items():
 p=E/'persistent-string-promotion-final-boundary-review-root-launch-v6'/name;assert sha(read(p))==h;baselines[str(p)]=h
def save(name,v):
 b=(json.dumps(v,indent=2,sort_keys=True)+'\n').encode();p=H/name
 with p.open('xb')as f:f.write(b)
 return ref(p,sha(b))
manifest=save('component-manifest.json',{'schema':'persistent_string_promotion_boundary_root_launch_v7_component_manifest_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'files':files,'file_count':len(files),'checked_baseline_source_files':baselines,'generator':ref(H/'adapt.py',files[str(H/'adapt.py')]),'pending_parameters':ref(H/'PARAMETERS.pending.json',files[str(H/'PARAMETERS.pending.json')]),'unresolved_roles':['boundary_source_root_review'],'source_component_only':True,'runtime_candidates_generated':False,**F})
freeze=save('component-freeze.json',{'schema':'persistent_string_promotion_boundary_root_launch_v7_component_freeze_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'manifest':manifest,'file_count':len(files),'source_component_review_ready':True,'runtime_candidates_generated':False,'final_runtime_source_freeze_issued':False,'unresolved_driver_root_explicit_null_in_parameters_only':True,'final_specialization_requires_real_root_anchor':True,'actual_seal_tool_return_will_be_retained_outside_manifest':str(H/'component-seal-tool-return.json'),**F})
print(json.dumps({'manifest':manifest,'freeze':freeze,'files':len(files),'runtime_candidates_generated':False,'remaining_unknown':'boundary_source_root_review SHA256'},sort_keys=True))
