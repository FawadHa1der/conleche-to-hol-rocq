"""Root source-only conservation review of writer V4 and concrete templates."""
import ast,datetime,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';P='persistent-string-promotion-'
H=E/(P+'gate-materialization-source-v4');OLD=E/(P+'gate-materialization-source-v3');checked={}
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.suffix in ('.json','.py','.txt','.md','.diff')
 s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1 and p.resolve()==p and s.st_size<=16*2**20
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h,str(p)
 a=p.lstat();assert all(getattr(s,k)==getattr(a,k)for k in ('st_mode','st_nlink','st_dev','st_ino','st_size','st_mtime_ns','st_ctime_ns'))
 assert str(p)not in checked or checked[str(p)]==d;checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def defs(s):return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
peerpath=C/(P+'gate-materialization-independent-source-review-v4.json')
peer=doc(peerpath,'2caafaca145574ec2d40b1b7b0113e6a80709c1f69712d4d2ae55e8999f754d5')
assert peer['schema']=='persistent_string_promotion_gate_materialization_independent_source_review_v4'
assert peer['source_review_passed']is True and peer['blocking_findings']==[]and peer['reviewer']!='root'
assert all(peer[k]is False for k in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'))
for p,h in peer['checked_files'].items():read(p,h)
manifest=doc(H/'manifest.json','7f3a53720976520772bd6a34b83f783edc702a40f5063f758ae60831b412500a')
freeze=doc(H/'freeze.json','dca6c7bac571a2fe26afca87087b68ef010055200e459b2a15771384c7d3d095')
for p,h in manifest['checked_files'].items():assert len(read(p,h))==manifest['file_sizes'][p]
for key in ('independent_manifest','independent_freeze'):
 r=peer[key];doc(r['path'],r['sha256'])
old=read(OLD/'materialize.py','9847b8bd2c0b364cb9a1580fa7aa763074f0eec42aa5d985d1fbfb5863de7d92').decode()
new=read(H/'materialize.py','0084dae03b1b637a6c36526914ae8d05772c0ea76acb207ff4ff1e21e517e546').decode()
assert freeze['source']==ref(H/'materialize.py')
olddefs,newdefs=defs(old),defs(new);assert olddefs.keys()==newdefs.keys()and len(olddefs)==32
assert olddefs['preflight'].count('finite8192')==1
assert newdefs['preflight']==olddefs['preflight'].replace('finite8192','finite16384')
assert all(olddefs[k]==newdefs[k]for k in olddefs if k!='preflight')
allowed=set('SELF ATTEMPT REQUEST ROOT_REVIEW CAPSULE REPORT PREPARATION_ACCEPTANCE BOUNDARY_ACCEPTANCE BOUNDARY_COLLECTION DEST MATERIALIZER MATERIALIZER_SHA MATERIALIZER_REVIEW MATERIALIZER_REVIEW_SHA MAX_FILES'.split())
def filtered(s):
 return [ast.dump(n)for n in ast.parse(s.replace('finite8192','finite16384')).body if not(isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in allowed)]
assert filtered(old)==filtered(new)
record=doc(H/'source-generation.json');params=doc(H/'source-parameters.resolved.json')
assert set(record['changed_assignments'])==allowed and record['source_parameters']==params['writer_parameters']
assignments={n.targets[0].id:n.value for n in ast.parse(new).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
for key,value in record['source_parameters'].items():
 n=assignments[key];actual=ast.literal_eval(n.args[0])if isinstance(n,ast.Call)else ast.literal_eval(n);assert actual==value
assert record['source_parameters']['MAX_FILES']==16384 and record['capsule_reserved_slots']==2
assert "0<len(pins)<=MAX_FILES-2"in newdefs['derive_final_map']and "0<len(pins)<=MAX_FILES"in newdefs['preflight']
assert 'MAX_LEAF=256*2**20;MAX_TOTAL=2*2**30'in new
for name,r in params['future_actual_anchors'].items():assert r['sha256']is None
assert record['future_runtime_hashes_embedded']is record['future_driver_source_clearance_claimed']is False
mat=E/(P+'boundary-builder-source-v7/materialize_boundary.py')
read(mat,'428479310665bb196248277517a1f689094603b645132fd2056188c3db226f2d')
matroot=C/(P+'boundary-builder-root-source-review-v7.json');mr=doc(matroot,'054d13424e98471c11ba4c73a3cd4b3f4d17ace1e062a6703d33b63bd781daf0')
assert mr['source_review_passed']is True and mr['blocking_findings']==[]and mr['checked_files'][str(mat)]==checked[str(mat)]
mpr=mr['independent_source_review'];mp=doc(mpr['path'],mpr['sha256']);assert mp['source_review_passed']is True and mp['blocking_findings']==[]
assert record['source_parameters']['MATERIALIZER_SHA']==checked[str(mat)]and record['source_parameters']['MATERIALIZER_REVIEW_SHA']==checked[str(matroot)]
oldcmd=doc(OLD/'command-template.json');cmd=doc(H/'command-template.json');argv=list(oldcmd['argv']);argv[5:8]=[str(H/'materialize.py'),checked[str(H/'materialize.py')],checked[str(H/'materialize.py')]]
assert cmd==dict(oldcmd,argv=argv,root_request_path=str(C/(P+'gate-materialization-root-request-v7.json')))
assert len(argv)==9 and argv[-1]is None
loader=read(E/'hol-completed-audit-failure-preservation-source-v1/exact-source-dispatch-guard.py.txt','3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694').decode();assert argv[4]==loader
read(H/'guard-command-template.json','c2f3f443a146087d39b34ee2dcc17a02c48c9fc30921effd36815870c885ed42')
read(E/(P+'recovery-gate-source-v12/guard-command-template.json'),'c2f3f443a146087d39b34ee2dcc17a02c48c9fc30921effd36815870c885ed42')
terminal=doc(H/'terminal-collection-contract.json');prior=doc(OLD/'terminal-collection-contract.json')
prior['collection_path']=str(E/(P+'gate-materialization-root-launch-v7/tool-terminal-collection.json'));prior['outcome_path']=str(E/(P+'gate-materialization-v7/outcome.json'))
assert terminal==prior and terminal['poll_fields']==['tool','arguments','tool_result','recorded_utc']and len(terminal['collection_fields'])==11
request=doc(H/'root-request-template.json');oldrequest=doc(OLD/'root-request-template.json');oldrequest['source']=ref(H/'materialize.py');assert request==oldrequest
contract=E/(P+'boundary-preparation-acceptance-contract-v9.json');doc(contract,'c1ee8589d378819348a9ef8636e57e041a3674981dcb237ee54c0b80541fb231')
read(Path(__file__).resolve())
result={'schema':'persistent_string_promotion_gate_materialization_root_source_review_v4','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source':ref(H/'materialize.py'),'independent_source_review':ref(peerpath),'source_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(checked.items())),'changed_assignments':sorted(allowed),'changed_existing_definitions':['preflight diagnostic label only'],'other31_definitions_byte_identical':True,'remaining_module_AST_identical':True,'exact_loader_to_main_source_hash_handoff_verified':True,'count_cap':16384,'capsule_reserved_slots':2,'unchanged_leaf_byte_cap':256*2**20,'unchanged_total_byte_cap':2*2**30,'current_acceptance_contract':ref(contract),'future_actual_anchor_hashes_embedded':False,'actual_gate_issued':False,'actual_process_scan_performed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
out=C/(P+'gate-materialization-root-source-review-v4.json');b=(json.dumps(result,sort_keys=True,indent=2)+'\n').encode();out.open('xb').write(b)
print(json.dumps({'review':str(out),'sha256':hashlib.sha256(b).hexdigest(),'checked_files':len(checked),'source_review_passed':True,'full_port_complete':False}))
