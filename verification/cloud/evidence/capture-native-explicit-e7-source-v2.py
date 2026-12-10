"""Exactly 236 root-authorized source leaves; no recursive or compiled acquisition."""
from pathlib import Path
import hashlib,json,os,stat,sys
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
OUT=C/'evidence/native-explicit-e7-source-capture-v2'
REQUEST=C/'native-explicit-e7-source-acquisition-request-v2.json'
CLEARANCE=C/'native-explicit-e7-source-acquisition-root-clearance-v2.json'
REQUEST_SHA='ccf86090e1e7d6150e553ba2ddd38eedba746293c862de04079026a6ce90bc42'
CLEARANCE_SHA='21c55ad46f6dab4b8e37beded8a97fb9c598928cf0e7ad91582fd31f8170b3f8'
def require(v,m):
    if not v:raise ValueError(m)
def digest(b):return hashlib.sha256(b).hexdigest()
def ident(s):return [s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns]
def ancestors(p):
    require(p.is_absolute()and str(p)==str(Path(str(p)))and '..'not in p.parts,'lexical canonical path')
    found={}
    for a in reversed(p.parents):
        s=a.lstat();require(stat.S_ISDIR(s.st_mode)and not stat.S_ISLNK(s.st_mode),'canonical nonsymlink ancestor '+str(a));found[str(a)]=ident(s)
    return found
def read_leaf(p,n,h):
    dirs=ancestors(p);a=p.lstat();require(stat.S_ISREG(a.st_mode)and a.st_nlink==1,'regular single-link leaf')
    fd=os.open(p,os.O_RDONLY|os.O_NOFOLLOW)
    try:
        require(ident(os.fstat(fd))==ident(a),'descriptor identity');chunks=[];total=0
        while True:
            b=os.read(fd,min(65536,n-total+1))
            if not b:break
            chunks.append(b);total+=len(b);require(total<=n,'source exceeds exact size')
        raw=b''.join(chunks);require(ident(os.fstat(fd))==ident(a),'open descriptor changed')
    finally:os.close(fd)
    require(len(raw)==n and digest(raw)==h,'source size/hash mismatch')
    require(ident(p.lstat())==ident(a)and ancestors(p)==dirs,'source path changed')
    return raw,ident(a),dirs
def save(p,value):
    with p.open('x')as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n');f.flush();os.fsync(f.fileno())
def control(p,h):
    n=p.lstat().st_size;return read_leaf(p,n,h)
def run():
    request_raw,request_id,_=control(REQUEST,REQUEST_SHA);request=json.loads(request_raw)
    clearance_raw,clearance_id,_=control(CLEARANCE,CLEARANCE_SHA);clearance=json.loads(clearance_raw)
    require(clearance['source_only_capture_authorized']is True and clearance['destination']==str(OUT),'exact capture clearance')
    require(clearance['request']=={'path':str(REQUEST),'sha256':REQUEST_SHA}and clearance['required_capture_contract']==request['capture_contract'],'exact authorized contract')
    rows=request['files'];require(len(rows)==236 and sum(r['bytes']for r in rows)==4131868,'bounded request')
    require(len({r['original_absolute_path']for r in rows})==236 and len({r['destination_relative']for r in rows})==236,'unique exact leaves')
    for r in rows:
        p=Path(r['original_absolute_path']);require(str(p).startswith(request['recorded_source_root'])and str(p).endswith('.lean'),'only authorized source root/extension')
        rel=Path(r['destination_relative']);require(not rel.is_absolute()and '..'not in rel.parts and rel.suffix=='.lean','source destination')
    source=Path(__file__).read_bytes();OUT.mkdir(exist_ok=False)
    records={};parent_ids={};current=None;stage='controls'
    try:
        for name,raw in [('request.json',request_raw),('root-clearance.json',clearance_raw),('capture-source.py',source)]:
            with (OUT/name).open('xb')as f:f.write(raw);f.flush();os.fsync(f.fileno())
        for row in rows:
            current=row['module'];stage='source read';p=Path(row['original_absolute_path']);raw,source_id,dirs=read_leaf(p,row['bytes'],row['sha256'])
            for a,di in dirs.items():require(a not in parent_ids or parent_ids[a]==di,'source ancestor changed across capture');parent_ids[a]=di
            destination=OUT/row['destination_relative'];destination.parent.mkdir(parents=True,exist_ok=True);stage='exclusive snapshot'
            with destination.open('xb')as f:f.write(raw);f.flush();os.fsync(f.fileno())
            destination.chmod(0o444);copied,copy_id,_=read_leaf(destination,row['bytes'],row['sha256']);require(copied==raw,'snapshot readback differs')
            records[current]={'original':str(p),'snapshot':str(destination),'inventory_key':row['inventory_key'],'sha256':row['sha256'],'bytes':row['bytes'],'source_identity':source_id,'snapshot_identity':copy_id,'reason':row['reason']}
        stage='full original reread'
        for row in rows:
            current=row['module'];raw,source_id,dirs=read_leaf(Path(row['original_absolute_path']),row['bytes'],row['sha256'])
            require(source_id==records[current]['source_identity'],'original changed before reread')
            require(all(parent_ids[a]==di for a,di in dirs.items()),'ancestor changed before final reread')
            copied,copy_id,_=read_leaf(Path(records[current]['snapshot']),row['bytes'],row['sha256'])
            require(copied==raw and copy_id==records[current]['snapshot_identity'],'final snapshot readback/identity')
        require(control(REQUEST,REQUEST_SHA)[1]==request_id and control(CLEARANCE,CLEARANCE_SHA)[1]==clearance_id,'capture authority changed')
        require(Path(__file__).read_bytes()==source,'capture source changed')
        result={'schema':'native_explicit_e7_exact_source_capture_v2','status':'all_exact_source_leaves_copied_and_rehashed','request_sha256':REQUEST_SHA,'root_clearance_sha256':CLEARANCE_SHA,'file_count':236,'bytes':4131868,'files':records,'source_ancestor_identities':parent_ids,'all_source_bytes_and_identities_unchanged':True,'all_exclusive_plain_snapshots_rehashed':True,'no_dynamic_extension':True,'compiled_artifacts_providers_or_tools_read':False,'actual_runtime_or_proof_command':False,'source_header_closure_complete':False,'runtime_acceptance':False,'proof_acceptance':False,'full_port_complete':False}
        save(OUT/'result.json',result)
        paths=[OUT/'request.json',OUT/'root-clearance.json',OUT/'capture-source.py',OUT/'result.json']+[Path(r['snapshot'])for r in records.values()]
        save(OUT/'manifest.json',{'schema':'native_explicit_e7_exact_source_capture_manifest_v2','files':{str(p.relative_to(OUT)):{'bytes':p.lstat().st_size,'sha256':digest(p.read_bytes())}for p in paths},'source_only':True,'runtime_acceptance':False,'proof_acceptance':False,'full_port_complete':False})
        print(json.dumps({'files':236,'bytes':4131868,'result_sha256':digest((OUT/'result.json').read_bytes()),'manifest_sha256':digest((OUT/'manifest.json').read_bytes()),'full_port_complete':False}),flush=True)
    except BaseException as e:
        save(OUT/'failure.json',{'schema':'native_explicit_e7_source_capture_failure_v2','stage':stage,'current_module':current,'exception':type(e).__name__+': '+str(e),'completed_records':records,'preserved_partial_evidence':True,'runtime_acceptance':False,'proof_acceptance':False,'full_port_complete':False});raise
run()
