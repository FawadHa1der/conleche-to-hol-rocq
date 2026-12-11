#!/usr/bin/env python3
from pathlib import Path
import hashlib,json,datetime,stat
H=Path(__file__).parent
def enc(v):return (json.dumps(v,sort_keys=True,indent=2)+'\n').encode()
def desc(p):
 a=p.stat();assert stat.S_ISREG(a.st_mode) and a.st_nlink==1 and a.st_size<=16*2**20 and p.resolve()==p
 b=p.read_bytes();z=p.stat();assert (a.st_dev,a.st_ino,a.st_size,a.st_mtime_ns)==(z.st_dev,z.st_ino,z.st_size,z.st_mtime_ns)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def put(name,v):
 p=H/name
 with p.open('xb') as f:f.write(enc(v))
 return desc(p)
names=['assemble.py','history.json','derivation-report.json','checked-metadata.json','independent-vector-tool-return.json','source-creation-tool-return.json','assembly-tool-return.json','seal.py']
files=[desc(H/n) for n in names]
assert files[0]['sha256']=='498582f31175755f2faafd0e195031430461f937d85196fec5b1977ed366b930'
assert files[1]['sha256']=='56566dd43f85e499d9bb44e37ea2f07f806629eff70ae96fed65fe7a0241b0cd'
assert files[2]['sha256']=='a8cf0a43a4b449d235217f1827495745b8ee926712374430243d65469ff966b5'
assert files[3]['sha256']=='879c96e1f6a8531106c8c8501102a6b20a61642b412cdbba4ceb0fe26af1dc76'
manifest=put('manifest.json',{'schema':'persistent_string_promotion_generation7_history_source_manifest_v1','files':files,'file_count':len(files),'proof_acceptance':False,'full_port_complete':False})
freeze=put('freeze.json',{'schema':'persistent_string_promotion_generation7_history_source_freeze_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'manifest':manifest,'history':files[1],'metadata_only':True,'whole_failed_generation_archived':False,'complete_control_union_accepted':False,'proof_acceptance':False,'full_port_complete':False,'no_further_author_writes_except_exact_freeze_tool_return':True})
print(json.dumps({'manifest':manifest,'freeze':freeze,'file_count':len(files),'history':files[1]},sort_keys=True))
