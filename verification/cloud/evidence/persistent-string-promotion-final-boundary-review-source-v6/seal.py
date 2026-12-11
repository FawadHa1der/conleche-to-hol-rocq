"""Seal the finite Driver V6 source/metadata packet, no operational entrypoints."""
import datetime,hashlib,json,os,stat
from pathlib import Path
H=Path(__file__).parent;E=H.parent
F={'execution_authorization':False,'compiler_launch_authorized':False,'actual_driver_executed':False,'actual_scan_executed':False,'gate_issued':False,'current_process_absence_observed':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
EX=(str(E/'persistent-string-promotion-boundary-preparation-v9/input-inventory.json'),'0c9aa5b42a10e8af49147c8f846f05219c2fd24c317ecc4430a41204bee551e8')
def read(p,d=None):
 p=Path(p);a=p.lstat();cap=32*2**20 if(str(p),d)==EX else 16*2**20
 assert p.resolve()==p and stat.S_ISREG(a.st_mode)and a.st_nlink==1 and a.st_size<=cap
 with p.open('rb')as f:
  q=os.fstat(f.fileno());assert(a.st_dev,a.st_ino,a.st_size,a.st_mtime_ns,a.st_ctime_ns)==(q.st_dev,q.st_ino,q.st_size,q.st_mtime_ns,q.st_ctime_ns);b=f.read(cap+1)
 z=p.lstat();assert(a.st_dev,a.st_ino,a.st_size,a.st_mtime_ns,a.st_ctime_ns)==(z.st_dev,z.st_ino,z.st_size,z.st_mtime_ns,z.st_ctime_ns)and len(b)==a.st_size
 h=hashlib.sha256(b).hexdigest();assert d is None or d==h;return b,h
def ref(p,d=None):return{'path':str(p),'sha256':read(p,d)[1]}
def save(p,v):
 b=(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode();assert len(b)<=16*2**20
 with p.open('xb')as f:f.write(b);f.flush();os.fsync(f.fileno())
 return ref(p)
for n in('manifest.json','freeze.json'):assert not(H/n).exists()
r=json.loads(read(H/'final-source-checks.json','9044664398e7496ad9342cd3168d591656f9acfdbcb1d1d62e5a1a28b98834d4')[0]);context=ref(H/'concrete-source-context.json','c6e8fcbb82cc43975a90bebf398dd56cd3f479b8bdcb3b2bef56f3b312364d84')
c=json.loads(read(Path(context['path']),context['sha256'])[0]);ret=json.loads(read(H/'final-context-tool-return.json')[0]);assert ret['chunk_id']=='9d42bf'and type(ret['exit_code'])is int and ret['exit_code']==0
assert len(r['checked_files'])==259 and len(c['required_root_driver_clearance_context_pins'])==251 and len(r['required_runtime_implementation_pins'])==15
files=dict(r['checked_files'])
for p,d in files.items():read(p,d)
owned=sorted(p for p in H.iterdir()if p.name not in('manifest.json','freeze.json','freeze-tool-return.json'))
assert len(owned)<=32 and all(p.is_file()and not p.is_symlink()for p in owned)
for p in owned:
 q=ref(p);assert q['path']not in files or files[q['path']]==q['sha256'];files[q['path']]=q['sha256']
assert all(files.get(p)==d for p,d in c['required_root_driver_clearance_context_pins'].items())
assert all(files.get(p)==d for p,d in r['required_runtime_implementation_pins'].items())
manifest=save(H/'manifest.json',{'schema':'persistent_string_promotion_final_boundary_review_source_manifest_v6','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'files':dict(sorted(files.items())),'file_count':len(files),'owned_file_count':len(owned),'source':r['source'],'context':context,'checks':ref(H/'final-source-checks.json'),'all15_physical_runtime_pins_in_manifest':True,'all251_required_context_pins_in_manifest':True,'source_metadata_only':True,'selected_payload_contents_read':False,**F})
freeze=save(H/'freeze.json',{'schema':'persistent_string_promotion_final_boundary_review_source_freeze_v6','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'manifest':manifest,'file_count':len(files),'source':r['source'],'context':context,'checks':ref(H/'final-source-checks.json'),'independent_final_source_review_pending':True,'root_final_source_review_pending':True,'actual_capsule_not_generated':True,**F})
print(json.dumps({'manifest':manifest,'freeze':freeze,'context':context,'source':r['source'],'file_count':len(files),'owned_file_count':len(owned),'context_count':251,'runtime_implementation_count':15,**F},sort_keys=True))
