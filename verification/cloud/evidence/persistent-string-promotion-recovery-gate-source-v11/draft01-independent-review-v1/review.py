"""Independent source and in-memory review of the frozen HELD V11 draft."""
import ast,copy,datetime,hashlib,json,math,re,shlex,stat
from pathlib import Path,PurePosixPath
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-recovery-gate-source-v11/draft01';O=Path(__file__).parent
checked={};checks=[]
def need(v,m):
 if not v:raise ValueError(m)
def check(name,v):need(v,name);checks.append(name)
def read(p,h=None):
 p=Path(p);b=p.read_bytes();d=hashlib.sha256(b).hexdigest();need(h is None or h==d,'pinned source changed '+str(p));checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
def reject(name,fn):
 try:fn()
 except (ValueError,KeyError,TypeError):checks.append(name)
 else:raise ValueError('unexpected acceptance '+name)
manifest=doc(H/'manifest.json','8cd5997d72e59a03414328124420d29b765ecd962b6772fd695a7ffb46b82984')
freeze=doc(H/'freeze.json');check('manifest exactly40 finite source and metadata files',len(manifest['files'])==40)
total=0
for p,row in manifest['files'].items():
 b=read(R/p,row['sha256']);need(len(b)==row['bytes'],'frozen size');total+=len(b)
check('complete frozen1794774 byte closure',total==1794774==freeze['checked_bytes'])
for key in ('actual_generation5_route_implemented','source_candidate_ready','production_guard_or_outer_generated','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'):
 check('frozen false '+key,freeze[key] is False)
check('freeze remains held89 author source checks',freeze['status']=='HELD' and freeze['author_checks']==89)
oldm=read(E/'persistent-string-promotion-recovery-gate-source-v10/source_migration.py','54e6e9cfcd1ad403185e9bf238d5f5e919f1e5712b513945e311672dce9aecd5').decode()
newm=read(H/'source_migration_v11.draft.py','695499401750145e313ac7b67ac21151e3259fa422468cdb0b9b67b5ec682d72').decode()
oldh=read(E/'persistent-string-promotion-recovery-gate-source-v10/recovery_operational_v10.py','424a4e0f78b1c93a16caa74087af226ab4819a2df175763dfd1c9c3ff2ff3685').decode()
newh=read(H/'recovery_operational_v11.draft.py','c2d018e89fbf7bb29f4e1789ad5ab3cfaf8a2aadf59c1349a6b8c51179721d42').decode()
check('complete original V10 migration prefix exact',newm.startswith(oldm))
def defs(s):return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
om,nm,oh,nh=map(defs,(oldm,newm,oldh,newh))
check('every old migration function and class unchanged',all(nm.get(k)==v for k,v in om.items()))
changed={k for k in oh if nh.get(k)!=oh[k]}
check('exact three changed old helper definitions',changed=={'v10_historical_checked_map','later_history','validate'})
check('exact three added helper definitions',set(nh)-set(oh)=={'v11_history_require_activation','v11_receipt_exit','v11_generation5_collected_pair'})
def assigns(s):
 return {n.targets[0].id:ast.dump(n,include_attributes=False)for n in ast.parse(s).body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name)}
oa,na=assigns(oldh),assigns(newh);check('every old helper assignment unchanged',all(na.get(k)==v for k,v in oa.items()))
check('later history exit replacement exactly once',oh['later_history'].count("rc=nat(receipt['exit_code'],'later receipt exit')")==1 and nh['later_history'].count('rc=v11_receipt_exit(inputs,job,value,receipt)')==1)
def load(s,ns):
 nodes=[n for n in ast.parse(s).body if isinstance(n,(ast.Assign,ast.FunctionDef,ast.ClassDef))]
 exec(compile(ast.Module(body=nodes,type_ignores=[]),'<independent in-memory definitions>','exec'),ns);return ns
support={'datetime':datetime,'hashlib':hashlib,'json':json,'Path':PurePosixPath,'re':re,'math':math,'ast':ast,'shlex':shlex,'copy':copy}
h=load(newh,dict(support));m=load(newm,{**support,'ROOT':PurePosixPath(str(R)),'CLOUD':PurePosixPath(str(C)),'require':need,'same_json':h['same']})
class BackendTouched(RuntimeError):pass
class Bomb:
 def __getattr__(self,k):raise BackendTouched('forbidden backend read '+k)
held=[('migration recipe',lambda:m['v11_verify_current_recipe'](Bomb(),None,None,None,None)),('migration provenance',lambda:m['v11_pool_provenance'](Bomb(),None)),('helper validation',lambda:h['validate'](Bomb(),None,None,None,None,None,None,None,None)),('helper history',lambda:h['later_history'](Bomb(),None,None,None,None)),('generation5 stub',lambda:h['v11_generation5_collected_pair'](Bomb(),None,None,None))]
for name,fn in held:reject('HELD rejects before any backend access: '+name,fn)
check('eleven null inert anchors stay exact',len(m['V11_ACTUAL_ANCHORS'])==11 and all(v is None for v in m['V11_ACTUAL_ANCHORS'].values()))
check('three null route pins and ten null history bindings',len(m['V11_GENERATION5_ROUTE'])==3 and len(h['V11_HISTORY_ACTUAL_BINDINGS'])==10 and all(v is None for v in [*m['V11_GENERATION5_ROUTE'].values(),*h['V11_HISTORY_ACTUAL_BINDINGS'].values()]))
class Memory:
 def __init__(self):self.calls=[];self.observations={'sentinel':7}
 def file(self,p,d=None):self.calls.append(('file',str(p),d));return d
 def bind(self,p,d,retain=True,gate=False):self.calls.append(('bind',str(p),d,retain,gate));return b'fictional bytes'
 def json(self,p,d=None):self.calls.append(('json',str(p),d));return {'fictional':True}
prov={'schema':'persistent_string_promotion_v11_pool_historical_source_provenance_v1','manifest':{'path':m['V11_POOL_MANIFEST'],'sha256':'1'*64},'archive':{'path':str(PurePosixPath(m['V11_POOL_MANIFEST']).parent/'whole-failed-generation.tar.gz'),'sha256':'2'*64},'before_source':{'path':m['V11_POOL_BEFORE'],'sha256':m['V11_POOL_OLD']}}
for mode in ('snapshot','bound'):
 mem=Memory();view=m['V11PoolHistoricalSourceView'](mem,mode,copy.deepcopy(prov));start=len(mem.calls)
 view.file(m['V11_POOL_SOURCE'],m['V11_POOL_OLD']);check(mode+' maps only old Pool to retained physical path',mem.calls[-1][1:3]==(m['V11_POOL_BEFORE'],m['V11_POOL_OLD']))
 view.file(m['V10_OLD_SOURCE'],m['V10_NEW_SHA']);check(mode+' leaves current Loop9b physical',mem.calls[-1][1:3]==(m['V10_OLD_SOURCE'],m['V10_NEW_SHA']))
 view.file('/fictional/third.v','3'*64);check(mode+' preserves ordinary third request',mem.calls[-1][1:3]==('/fictional/third.v','3'*64))
 for digest in (None,m['V11_POOL_NEW'],'0'*64,True):reject(mode+' rejects non-old historical Pool '+str(digest),lambda digest=digest:view.file(m['V11_POOL_SOURCE'],digest))
 reject(mode+' rejects wrong retained source digest',lambda:view.file(m['V11_POOL_BEFORE'],'0'*64))
 check(mode+' leaves physical observation dictionary untouched',mem.observations=={'sentinel':7})
 view.json(m['V11_POOL_SOURCE'],m['V11_POOL_OLD']);check(mode+' JSON selector retains expected digest',mem.calls[-1]==('json',m['V11_POOL_BEFORE'],m['V11_POOL_OLD']))
 reject(mode+' rejects a gate through historical view',lambda:view.bind(m['V11_POOL_SOURCE'],m['V11_POOL_OLD'],gate=True))
for key in ('manifest','archive','before_source'):
 bad=copy.deepcopy(prov);bad[key]['path']='/fictional/replaced';reject('reject changed provenance path '+key,lambda bad=bad:m['V11PoolHistoricalSourceView'](Memory(),'snapshot',bad))
bad=copy.deepcopy(prov);bad['extra']=None;reject('reject provenance extra fields',lambda:m['V11PoolHistoricalSourceView'](Memory(),'snapshot',bad))
reject('reject unsupported reader mode',lambda:m['V11PoolHistoricalSourceView'](Memory(),'unsafe',prov))
# Inspect exact original verifier composition: no production predicate is run.
core=ast.parse(nm['_v11_verify_current_recipe']).body[0]
calls=[n for n in ast.walk(core)if isinstance(n,ast.Call)]
v10calls=[n for n in calls if isinstance(n.func,ast.Name)and n.func.id=='v10_verify_current_recipe']
check('one unchanged V10 verifier invoked through Pool-only reader',len(v10calls)==1 and ast.unparse(v10calls[0].args[0])=="V11PoolHistoricalSourceView(snapshot, 'snapshot', pool_provenance)")
check('current canonical closure uses unwrapped snapshot',"snapshot.file(ROOT / row['path'], row['sha256'])" in ast.unparse(core))
check('recipe anchor comparison remains historical null shape',"same_json(recipe['actual_anchors'], V11_ACTUAL_ANCHORS)" in ast.unparse(core))
metadata=doc(h['V11_FAILURE_METADATA']['path'],h['V11_FAILURE_METADATA']['sha256'])
receipt=doc(E/'persistent-string-promotion-v5-failure-root-metadata-v1/retained/failed-attempt/receipt.json',h['V11_FAILED_RECEIPT']['sha256'])
prefix='/workspace/.proof-native/linux-persistent-string-promotion-v5/evidence/'
job={'session_id':73700,'role':'ordinary_proof_or_audit','exit_code':1,'actual_command_count':115,'all_command_receipts_listed':True,'receipt_refs':[{'path':p,'sha256':d}for p,d in metadata['checked_files'].items()if p.startswith(prefix)and p.endswith('/receipt.json')],**copy.deepcopy(h['V11_FAILED_JOB_ANCHORS'])}
class ReceiptMemory:
 def __init__(self,md=None):self.md=copy.deepcopy(metadata if md is None else md)
 def doc(self,ref):need(ref==h['V11_FAILURE_METADATA'],'only pinned retained metadata');return self.md
def run(j=None,r=None,ref=None,md=None):return h['v11_receipt_exit'](ReceiptMemory(md),job if j is None else j,h['V11_FAILED_RECEIPT']if ref is None else ref,receipt if r is None else r)
check('exact retained stopped receipt returns raw integer -15',type(run())is int and run()==-15)
for code in (0,1,127):check('old nonnegative branch has no new metadata read '+str(code),h['v11_receipt_exit'](Bomb(),None,None,{'exit_code':code})==code)
for code in (-1,-9,-16,True,False,'-15',-15.0,None):
 rc=copy.deepcopy(receipt);rc['exit_code']=code;reject('reject unsupported exit '+repr(code),lambda rc=rc:run(r=rc))
for key,value in [('session_id',73701),('session_id',True),('role','whole_failed_generation_preservation'),('exit_code',0),('actual_command_count',114),('all_command_receipts_listed',False)]:
 j=copy.deepcopy(job);j[key]=value;reject('reject job mutation '+key+' '+str(value),lambda j=j:run(j=j))
for key in ('collection','outcome','launch_start'):
 j=copy.deepcopy(job);j[key]['sha256']='f'*64;reject('reject changed job anchor '+key,lambda j=j:run(j=j))
mutations=[('negative success',lambda r:r.update(status='command_passed_not_proof_accepted')),('missing stop action',lambda r:r.update(stop_action=[])),('wrong signal',lambda r:r['stop_action'][0].update(signal=9)),('wrong stop start ticks',lambda r:r['stop_action'][0].update(start_ticks=3927350)),('wrong leader parent',lambda r:r['leader'].update(ppid=1)),('wrong leader type',lambda r:r['leader'].update(pid=True)),('wrong compiler module',lambda r:r['command'].__setitem__(-1,'Different.v')),('wrong current directory',lambda r:r.update(cwd='/fictional')) ,('weakened timeout',lambda r:r['policy'].update(timeout_seconds=301)),('weakened RSS',lambda r:r['policy'].update(rss_cap_bytes=8*2**30)),('proof accepted',lambda r:r.update(proof_acceptance=True)),('full complete',lambda r:r.update(full_port_complete=True))]
for name,mut in mutations:
 r=copy.deepcopy(receipt);mut(r);reject('reject '+name,lambda r=r:run(r=r))
j=copy.deepcopy(job);j['receipt_refs'][-1]=j['receipt_refs'][0];reject('reject repeated receipt descriptor',lambda:run(j=j))
for key in ('whole_failed_generation_archived','complete_control_union_accepted','fresh_current_absence_observed','kernel_audit_performed','failed_generation_reusable_or_accepted','proof_acceptance','full_port_complete'):
 md=copy.deepcopy(metadata);md[key]=True;reject('reject mutation of frozen metadata false '+key,lambda md=md:run(md=md))
ref=copy.deepcopy(h['V11_FAILED_RECEIPT']);ref['sha256']='0'*64;reject('reject different receipt identity',lambda:run(ref=ref))
read(Path(__file__))
report={'schema':'promotion_v11_held_independent_source_review_v1','reviewer':'held_draft_independent','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'HELD','source_review_passed_for_held_scope':True,'production_integration_review_passed':False,'blocking_findings_for_held_scope':[],'check_count':len(checks),'checks':checks,'checked_files':checked,'scope':'Independent frozen40file closure, original V10 source conservation, AST composition, fictional reader routing and exact retained stopped-receipt metadata mutations. No production Snapshot/BoundInputs, archive read/decode, live scan, preparation or proof execution. Original V4/V5 recipe authority was not replayed.','limitations':['Generation5 collection route is an explicit rejecting stub.','Eleven null anchors are also compared to inert recipe metadata. Successor activation must separate immutable null shape from actual source pins; do not fill this dictionary in place.','Future gate/absence/boundary authority must be validated by phase-specific runtime inputs, not source constants that create a preparation cycle.','Pool view accepts already validated provenance; caller must run full history/provenance checks before constructing it.','No actual archive64642 untimed-poll route is implemented in this draft.'],'runtime_input_payload_read':False,'actual_generation5_route_implemented':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
p=O/'review.json'
with p.open('x')as f:json.dump(report,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checks':len(checks),'source_review_passed_for_held_scope':True,'full_port_complete':False}))
