"""Seal finite assembly source and metadata checks without issuing root history."""
import hashlib,json,stat
from pathlib import Path
H=Path(__file__).parent
def raw(p):
 s=p.lstat();assert p.is_absolute()and p.resolve()==p and stat.S_ISREG(s.st_mode)and s.st_nlink==1
 b=p.read_bytes();a=p.lstat();assert all(getattr(s,k)==getattr(a,k)for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'));return b
def sha(p):return hashlib.sha256(raw(p)).hexdigest()
def ref(p):return {'path':str(p),'sha256':sha(p)}
def save(name,data):
 p=H/name;p.open('x').write(json.dumps(data,indent=2,sort_keys=True)+'\n');return ref(p)
checks=json.loads(raw(H/'source-checks.json'));assert checks['check_count']==22 and checks['fictional_mutation_checks']==20 and checks['actual_root_history_issued']is False
assert len(checks['checked_metadata_files'])==130
for p,h in checks['checked_metadata_files'].items():assert sha(Path(p))==h
paths=sorted(p for p in H.iterdir()if p.is_file());assert len(paths)==7
m=save('manifest.json',{'schema':'persistent_string_promotion_v11_history_assembly_source_manifest_v1','checked_files':{str(p):sha(p)for p in paths},'file_count':7,'checked_metadata_files':checks['checked_metadata_files'],'source_checks':22,'actual_root_history_issued':False,'runtime_payload_maps_dereferenced':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False})
f=save('freeze.json',{'schema':'persistent_string_promotion_v11_history_assembly_source_freeze_v1','manifest':m,'source':ref(H/'assemble.py'),'command_template':ref(H/'command-template.json'),'source_checks':ref(H/'source-checks.json'),'actual_root_history_issued':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':m,'freeze':f,'source':ref(H/'assemble.py'),'file_count':7,'checks':22,'actual_root_history_issued':False,'full_port_complete':False},sort_keys=True))
