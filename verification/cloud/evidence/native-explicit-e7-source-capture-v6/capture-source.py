"""Exactly 367 root-authorized source leaves; no recursive or compiled acquisition."""
from pathlib import Path
import hashlib,json,os,stat,sys
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
OUT=C/'evidence/native-explicit-e7-source-capture-v6'
REQUEST=C/'native-explicit-e7-source-acquisition-request-v6.json'
CLEARANCE=C/'native-explicit-e7-source-acquisition-root-clearance-v6.json'
REQUEST_SHA='66077982445cde7efad850b9ddaf1ef2a0be3d9b68ff424f0e262833a213053b'
CLEARANCE_SHA=sys.argv[1] if len(sys.argv)==2 else ''
def require(v,m):
    if not v:raise ValueError(m)
def digest(b):return hashlib.sha256(b).hexdigest()
def ident(s):return [s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns]
IDENTITY_FIELDS=['device','inode','mode','nlink','size','mtime_ns','ctime_ns']
READ_OBSERVATIONS={}
class IdentityMismatch(ValueError):
    def __init__(self,details):
        self.details=details
        super().__init__('identity mismatch: '+json.dumps(details,sort_keys=True))
def check_identity(before,after,path,kind,phase,observations):
    if before!=after:
        raise IdentityMismatch({'path':str(path),'kind':kind,'phase':phase,
            'changed_fields':{name:{'before':a,'after':b}for name,a,b in zip(IDENTITY_FIELDS,before,after)if a!=b},
            'before':before,'after':after,'observations':observations})
def ancestors(p):
    require(p.is_absolute()and str(p)==str(Path(str(p)))and '..'not in p.parts,'lexical canonical path')
    found={}
    for a in reversed(p.parents):
        s=a.lstat();require(stat.S_ISDIR(s.st_mode)and not stat.S_ISLNK(s.st_mode),'canonical nonsymlink ancestor '+str(a));found[str(a)]=ident(s)
    return found
def read_leaf(p,n,h):
    observations={'path':str(p),'ancestors_before':None,'leaf_before':None,'descriptor_open':None,'descriptor_after':None,'leaf_after':None,'ancestors_after':None}
    READ_OBSERVATIONS[str(p)]=observations
    dirs=ancestors(p);observations['ancestors_before']=dirs
    a=p.lstat();observations['leaf_before']=ident(a);require(stat.S_ISREG(a.st_mode)and a.st_nlink==1,'regular single-link leaf '+str(p))
    fd=os.open(p,os.O_RDONLY|os.O_NOFOLLOW)
    try:
        observations['descriptor_open']=ident(os.fstat(fd))
        check_identity(ident(a),observations['descriptor_open'],p,'leaf','before versus opened descriptor',observations);chunks=[];total=0
        while True:
            b=os.read(fd,min(65536,n-total+1))
            if not b:break
            chunks.append(b);total+=len(b);require(total<=n,'source exceeds exact size')
        raw=b''.join(chunks);observations['descriptor_after']=ident(os.fstat(fd))
        check_identity(ident(a),observations['descriptor_after'],p,'leaf','descriptor after read',observations)
    finally:os.close(fd)
    require(len(raw)==n and digest(raw)==h,'source size/hash mismatch')
    observations['leaf_after']=ident(p.lstat());observations['ancestors_after']=ancestors(p)
    check_identity(ident(a),observations['leaf_after'],p,'leaf','path after read',observations)
    require(set(observations['ancestors_after'])==set(dirs),'ancestor path set changed '+str(p))
    for ancestor,before in dirs.items():check_identity(before,observations['ancestors_after'][ancestor],ancestor,'ancestor','path after read',observations)
    return raw,ident(a),dirs
def save(p,value):
    with p.open('x')as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n');f.flush();os.fsync(f.fileno())
def control(p,h):
    n=p.lstat().st_size;return read_leaf(p,n,h)
def run():
    require(len(CLEARANCE_SHA)==64 and all(c in '0123456789abcdef'for c in CLEARANCE_SHA),'one externally supplied exact root-clearance SHA256 required')
    request_raw,request_id,_=control(REQUEST,REQUEST_SHA);request=json.loads(request_raw)
    clearance_raw,clearance_id,_=control(CLEARANCE,CLEARANCE_SHA);clearance=json.loads(clearance_raw)
    require(clearance['source_only_capture_authorized']is True and clearance['destination']==str(OUT),'exact capture clearance')
    require(clearance['request']=={'path':str(REQUEST),'sha256':REQUEST_SHA}and clearance['required_capture_contract']==request['capture_contract'],'exact authorized contract')
    rows=request['files'];require(len(rows)==367 and sum(r['bytes']for r in rows)==2676683,'bounded request')
    require(len({r['original_absolute_path']for r in rows})==367 and len({r['destination_relative']for r in rows})==367,'unique exact leaves')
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
            for a,di in dirs.items():
                if a in parent_ids:check_identity(parent_ids[a],di,a,'ancestor','across source leaves',READ_OBSERVATIONS[str(p)])
                parent_ids[a]=di
            destination=OUT/row['destination_relative'];destination.parent.mkdir(parents=True,exist_ok=True);stage='exclusive snapshot'
            with destination.open('xb')as f:f.write(raw);f.flush();os.fsync(f.fileno())
            destination.chmod(0o444);copied,copy_id,_=read_leaf(destination,row['bytes'],row['sha256']);require(copied==raw,'snapshot readback differs')
            records[current]={'original':str(p),'snapshot':str(destination),'inventory_key':row['inventory_key'],'sha256':row['sha256'],'bytes':row['bytes'],'source_identity':source_id,'snapshot_identity':copy_id,'reason':row['reason']}
        stage='full original reread'
        for row in rows:
            current=row['module'];raw,source_id,dirs=read_leaf(Path(row['original_absolute_path']),row['bytes'],row['sha256'])
            check_identity(records[current]['source_identity'],source_id,row['original_absolute_path'],'leaf','full original reread',READ_OBSERVATIONS[row['original_absolute_path']])
            for a,di in dirs.items():check_identity(parent_ids[a],di,a,'ancestor','full original reread',READ_OBSERVATIONS[row['original_absolute_path']])
            copied,copy_id,_=read_leaf(Path(records[current]['snapshot']),row['bytes'],row['sha256'])
            require(copied==raw,'final snapshot readback')
            check_identity(records[current]['snapshot_identity'],copy_id,records[current]['snapshot'],'leaf','final snapshot readback',READ_OBSERVATIONS[records[current]['snapshot']])
        check_identity(request_id,control(REQUEST,REQUEST_SHA)[1],REQUEST,'leaf','capture authority reread',READ_OBSERVATIONS[str(REQUEST)])
        check_identity(clearance_id,control(CLEARANCE,CLEARANCE_SHA)[1],CLEARANCE,'leaf','capture authority reread',READ_OBSERVATIONS[str(CLEARANCE)])
        require(Path(__file__).read_bytes()==source,'capture source changed')
        result={'schema':'native_explicit_e7_exact_source_capture_v6','status':'all_exact_source_leaves_copied_and_rehashed','request_sha256':REQUEST_SHA,'root_clearance_sha256':CLEARANCE_SHA,'file_count':367,'bytes':2676683,'files':records,'source_ancestor_identities':parent_ids,'all_source_bytes_and_identities_unchanged':True,'all_exclusive_plain_snapshots_rehashed':True,'no_dynamic_extension':True,'compiled_artifacts_providers_or_tools_read':False,'actual_runtime_or_proof_command':False,'source_header_closure_complete':False,'runtime_acceptance':False,'proof_acceptance':False,'full_port_complete':False}
        save(OUT/'result.json',result)
        paths=[OUT/'request.json',OUT/'root-clearance.json',OUT/'capture-source.py',OUT/'result.json']+[Path(r['snapshot'])for r in records.values()]
        save(OUT/'manifest.json',{'schema':'native_explicit_e7_exact_source_capture_manifest_v6','files':{str(p.relative_to(OUT)):{'bytes':p.lstat().st_size,'sha256':digest(p.read_bytes())}for p in paths},'source_only':True,'runtime_acceptance':False,'proof_acceptance':False,'full_port_complete':False})
        print(json.dumps({'files':367,'bytes':2676683,'result_sha256':digest((OUT/'result.json').read_bytes()),'manifest_sha256':digest((OUT/'manifest.json').read_bytes()),'full_port_complete':False}),flush=True)
    except BaseException as e:
        save(OUT/'failure.json',{'schema':'native_explicit_e7_source_capture_failure_v6','stage':stage,'current_module':current,'exception':type(e).__name__+': '+str(e),'identity_diagnostic':getattr(e,'details',None),'read_observations':READ_OBSERVATIONS,'completed_records':records,'preserved_partial_evidence':True,'runtime_acceptance':False,'proof_acceptance':False,'full_port_complete':False});raise
run()
