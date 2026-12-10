"""Root-authorized finite metadata diagnostic; no observer/guard/provider main.

Merge validates declared maps without reading arbitrary map-member files. Only
the exact three job records/requests and explicit repository JSON descriptor
edges selected by the unchanged V3 traversal are decoded.
"""
from pathlib import Path,PurePosixPath
import ast,hashlib,json,re,stat,os,sys
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');E=C/'evidence'
HERE=E/'hol-reconnect-map-diagnosis-v1'
run=sys.argv[1];opaque_path=HERE/(run+'-opaque.json')
opaque=json.loads(opaque_path.read_bytes())
reads={};documents={};current=[None];failure={};opaque_seen=[]
def read(p,h):
    p=Path(p);assert p.is_absolute() and str(p)==str(p.absolute()) and '..' not in p.parts
    parents={}
    for parent in reversed(p.parents):
        st=parent.lstat();assert stat.S_ISDIR(st.st_mode) and parent.resolve()==parent
        parents[parent]=(st.st_dev,st.st_ino,st.st_mode,st.st_nlink)
    def ident(st):return (st.st_dev,st.st_ino,st.st_mode,st.st_nlink,st.st_size,st.st_mtime_ns,st.st_ctime_ns)
    before=p.lstat();assert stat.S_ISREG(before.st_mode) and before.st_nlink==1 and p.resolve()==p and before.st_size<=64*1024**2
    fd=os.open(p,os.O_RDONLY|os.O_NONBLOCK|os.O_NOFOLLOW);chunks=[]
    try:
        assert ident(os.fstat(fd))==ident(before)
        while chunk:=os.read(fd,1024*1024):chunks.append(chunk)
        assert ident(os.fstat(fd))==ident(before)
    finally:os.close(fd)
    raw=b''.join(chunks);assert ident(p.lstat())==ident(before) and len(raw)<=64*1024**2 and hashlib.sha256(raw).hexdigest()==h
    for parent,old in parents.items():
        st=parent.lstat();assert (st.st_dev,st.st_ino,st.st_mode,st.st_nlink)==old and parent.resolve()==parent
    d=json.loads(raw);reads[str(p)]=h;documents[str(p)]=d;current[0]=str(p);return d
accept=read(C/'hol-completed-audit-preservation-root-acceptance-v1.json','06df4332dd83ba0f9ef61d30ccf7c7788d67c58142d4525ce11652719bb5d9e3')
review=read(C/'hol-remaining100-reconnect-root-source-review-v2.json','2dc23e7e2f0d58736df251659c3ee6675cabf57e41f0b654d46615d8902d5d24')
pins=dict(accept['checked_files'])
for p,h in review['checked_files'].items():assert p not in pins or pins[p]==h;pins[p]=h
old=read(E/'hol-remaining100-reconnect-v1/root-recovered-session.json','d35e0aa7f00d6bd836e198d690e8d5e52d6a7ae5a7e1ff8493473bcac0576dea')
source=(E/'prepare-hol-completed-audit-root-v3.py').read_bytes();assert hashlib.sha256(source).hexdigest()=='3d9bc1288ab19d32e50b5a2b601c5db498ba063970f1726b867455ddda6f1177'
text=source.decode();anchor="            control = snapshot.document(value)\n            nested_control_maps(snapshot, control)\n            queue.extend(nested_refs(control))"
replacement="""            control = snapshot.document(value)
            if value['path'] in OPAQUE:
                require(value['sha256'] == OPAQUE[value['path']]['sha256'], 'exact inert template hash differs')
                require(control.get('schema') == OPAQUE[value['path']]['schema'], 'exact inert template schema differs')
                OPAQUE_SEEN.append(dict(value))
                continue
            nested_control_maps(snapshot, control)
            queue.extend(nested_refs(control))"""
assert text.count(anchor)==1;text=text.replace(anchor,replacement)
names={'require','same','ref','nested_refs','nested_control_maps','collect_later_inputs'}
ns={'Path':PurePosixPath,'json':json,'re':re,'OPAQUE':opaque,'OPAQUE_SEEN':opaque_seen}
exec(compile(ast.Module(body=[n for n in ast.parse(text).body if isinstance(n,ast.Assign) or isinstance(n,ast.FunctionDef) and n.name in names],type_ignores=[]),'<diagnostic-only-exact-inert-template-branch>','exec'),ns)
assembly=(E/'hol-remaining100-reconnect-source-v2/assemble-certificate.py').read_bytes();assert hashlib.sha256(assembly).hexdigest()=='0846e82cc78de3813e895181d63eb983ef6431eacb96c212a6e762903791e6f9'
a={};exec(compile(ast.Module(body=[n for n in ast.parse(assembly).body if isinstance(n,ast.Assign)],type_ignores=[]),'<source-constants-only>','exec'),a)
def locations(obj,target,path=()):
    if obj is target:return [list(path)]
    result=[]
    if isinstance(obj,dict):
        for k,v in obj.items():result+=locations(v,target,(*path,k))
    elif isinstance(obj,list):
        for i,v in enumerate(obj):result+=locations(v,target,(*path,i))
    return result
class Snapshot:
    def __init__(self):self.files=dict(pins)
    def add(self,p,h):
        r=ns['ref'](p,h);p=r['path'];assert p not in self.files or self.files[p]==h,('conflicting pin',p);self.files[p]=h
    def merge(self,m):
        for p,h in m.items():
            try:self.add(p,h)
            except Exception as exc:
                failure.update(control_path=current[0],control_sha256=reads[current[0]],map_locations=locations(documents[current[0]],m),entry_path=p,value=h,value_type=type(h).__name__,error=type(exc).__name__+': '+str(exc));raise
    def document(self,r):self.add(r['path'],r['sha256']);return read(r['path'],r['sha256'])
    def json(self,p,h):return self.document({'path':str(p),'sha256':h})
s=Snapshot();jobs=[]
roots=[(82422,E/'hol-remaining100-completed-audit-outer-v2',E/'hol-remaining100-completed-audit-outer-v2'),(52489,E/'hol-completed-audit-failure-preservation-root-launch-v1',E/'hol-completed-audit-failure-preservation-outer-v1'),(11972,E/'hol-completed-audit-portable-root-launch-v1',E/'hol-completed-audit-portable-outer-v1')]
for sid,col,out in roots:
    job={'session_id':sid,'receipt_refs':a['KNOWN'][sid]['receipt_refs'],'all_command_receipts_listed':True,'unrecorded_child_group_identity':False}
    for k,p in [('collection',col/'tool-terminal-collection.json'),('outcome',out/'outer-outcome.json'),('launch_start',out/'launch-start.json')]:
        assert str(p) in pins,str(p);job[k]={'path':str(p),'sha256':pins[str(p)]}
    jobs.append(job)
draft=dict(old);draft.update(later_jobs=jobs,all_known_launcher_pids=sorted(set(old['all_known_launcher_pids'])|a['KNOWN_CONTROLS']))
summary=None
try:summary=ns['collect_later_inputs'](s,draft,PurePosixPath(E/'hol-remaining100-root-activation-v6/one-shot-gate.json'))
except Exception as exc:
    if not failure:failure.update(error=type(exc).__name__+': '+str(exc),control_path=current[0])
report={'schema':'hol_reconnect_v2_bounded_dry_control_closure_v1','run':run,'opaque_allowlist':opaque,'opaque_source_templates_fully_read_and_hashed':opaque_seen,'failure':failure or None,'control_graph_complete':not failure,'later_summary':summary,'checked_metadata':reads,'decoded_metadata_count':len(reads),'declared_input_pins':s.files,'declared_pin_count':len(s.files),'all_declared_file_contents_rehashed':False,'guard_observer_main_process_resource_archive_or_compiler_not_executed':True,'no_recovery_record_written':True,'proof_acceptance':False,'full_port_complete':False}
p=HERE/(run+'-result.json');p.open('x').write(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({'failure':failure or None,'control_graph_complete':not failure,'decoded_metadata_count':len(reads),'declared_pin_count':len(s.files),'opaque_templates':opaque_seen,'result':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()},sort_keys=True))
