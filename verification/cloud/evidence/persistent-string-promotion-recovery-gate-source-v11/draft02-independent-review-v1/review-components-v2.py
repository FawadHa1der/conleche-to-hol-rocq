"""Independent frozen V11 component review; metadata and in-memory readers only."""
import ast,copy,datetime,hashlib,json,math,re,shlex,sys
from pathlib import Path,PurePosixPath
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-recovery-gate-source-v11/draft02';O=Path(__file__).parent
checked={};checks=[]
def need(v,m):
 if not v:raise ValueError(m)
def check(n,v):need(v,n);checks.append(n)
def read(p,h=None):
 p=Path(p);b=p.read_bytes();d=hashlib.sha256(b).hexdigest();need(h is None or d==h,'changed '+str(p));checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
def reject(n,fn):
 try:fn()
 except (ValueError,KeyError,TypeError,AttributeError,IndexError):checks.append(n)
 else:raise ValueError('unexpected acceptance '+n)
need(len(sys.argv)==5,'migrationSHA helperSHA freezePath freezeSHA')
freeze=doc(Path(sys.argv[3]),sys.argv[4])
ms=read(H/'source_migration_v11.draft.py',sys.argv[1]).decode();hs=read(H/'recovery_operational_v11.draft.py',sys.argv[2]).decode()
oldms=read(E/'persistent-string-promotion-recovery-gate-source-v10/source_migration.py','54e6e9cfcd1ad403185e9bf238d5f5e919f1e5712b513945e311672dce9aecd5').decode()
oldhs=read(E/'persistent-string-promotion-recovery-gate-source-v10/recovery_operational_v10.py','424a4e0f78b1c93a16caa74087af226ab4819a2df175763dfd1c9c3ff2ff3685').decode()
def defs(s):
 nodes=[n for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))];need(len(nodes)==len({n.name for n in nodes}),'no duplicate definitions')
 return {n.name:ast.get_source_segment(s,n)for n in nodes}
om,nm,oh,nh=map(defs,(oldms,ms,oldhs,hs))
check('complete frozen V10 migration prefix unchanged',ms.startswith(oldms))
check('all V10 migration definitions byte-identical',all(nm.get(k)==v for k,v in om.items()))
check('exact three modified old helper functions',{k for k in oh if nh.get(k)!=oh[k]}=={'v10_historical_checked_map','later_history','validate'})
def assigns(s):return {n.targets[0].id:ast.dump(n,include_attributes=False)for n in ast.parse(s).body if isinstance(n,ast.Assign)and isinstance(n.targets[0],ast.Name)}
oa,na=assigns(oldhs),assigns(hs);check('all original helper global assignments unchanged',all(na.get(k)==v for k,v in oa.items()))
check('failed73700 exact control predicate wired once',nh['later_history'].count('v11_failed_job_controls(inputs,job,legacy)')==1)
check('generation5 route precedes unchanged V10 route',nh['later_history'].index('if v11_generation5_job(job):')<nh['later_history'].index('elif v10_full_collection_job(job):'))
support={'ast':ast,'copy':copy,'datetime':datetime,'hashlib':hashlib,'json':json,'math':math,'re':re,'shlex':shlex,'Path':PurePosixPath}
h={**support,'__name__':'independent_component_helper'};exec(compile(hs,'<frozen pure helper definitions>','exec'),h)
m={**support,'ROOT':PurePosixPath(str(R)),'CLOUD':PurePosixPath(str(C)),'require':need,'same_json':h['same'],'__name__':'independent_component_migration'};exec(compile(ms,'<frozen pure migration definitions>','exec'),m)
check('immutable V6 eleven-null anchor shape retained',len(m['V11_INERT_V6_ANCHORS'])==11 and all(v is None for v in m['V11_INERT_V6_ANCHORS'].values()))
static=m['V11_STATIC_PROVENANCE'];check('static provenance exactly eight completed descriptors',set(static)=={'canonical_promotion','v5_root_preservation_disposition','v5_independent_preservation_review','v5_whole_generation_manifest','v5_preservation_collection','v5_root_actual_review','v5_source_root_review','v5_source_peer_review'} and all(v is not None for v in static.values()))
check('helper static bindings equal migration bindings',h['same'](h['V11_HISTORY_STATIC_BINDINGS'],static))
static_docs={v['path']:doc(v['path'],v['sha256'])for v in static.values()}
class BoundOnly:
 def __init__(self,docs=None):self.docs=copy.deepcopy(static_docs if docs is None else docs);self.calls=[]
 def json(self,p,d=None):self.calls.append(('json',str(p),d));return copy.deepcopy(self.docs[str(p)])
 def bind(self,p,d,retain=True,gate=False):need(retain is False and gate is False,'only ordinary nonretained static check');self.calls.append(('bind',str(p),d));return b''
class Snapshot(BoundOnly):
 def file(self,p,d=None):self.calls.append(('file',str(p),d));return d
expected=[(m['V11_POOL_SOURCE'],m['V11_POOL_NEW']),(m['V11_POOL_BEFORE'],m['V11_POOL_OLD']),(m['V11_POOL_FAILED_SOURCE'],m['V11_POOL_OLD']),(m['V11_POOL_REPAIR_REVIEW']['path'],m['V11_POOL_REPAIR_REVIEW']['sha256'])]
for reader in (BoundOnly(),Snapshot()):
 m['v11_static_provenance'](reader)
 calls=[x[1:]for x in reader.calls if x[0]in('file','bind')]
 check(type(reader).__name__+' static checks exact unwrapped current and retained sources',calls==expected)
class Bomb:
 def __getattr__(self,n):raise RuntimeError('unexpected backend '+n)
for key in static:
 original=m['V11_STATIC_PROVENANCE'][key];m['V11_STATIC_PROVENANCE'][key]=None
 reject('missing static anchor fails before backend '+key,lambda:m['v11_static_provenance'](Bomb()))
 m['V11_STATIC_PROVENANCE'][key]=original
for key,field,value in [('canonical_promotion','source_repair_applied',False),('canonical_promotion','compiler_executed_for_repaired_source',True),('v5_root_preservation_disposition','preserved_by_sessions',[46479]),('v5_independent_preservation_review','usable_as_origin',True),('v5_whole_generation_manifest','kernel_executed',True),('v5_root_actual_review','per_poll_clock_chronology_claimed',True)]:
 altered=copy.deepcopy(static_docs);altered[static[key]['path']][field]=value
 reject('reject static content mutation '+key+'.'+field,lambda altered=altered:m['v11_static_provenance'](Snapshot(altered)))
class Memory:
 def __init__(self):self.calls=[];self.observations={'sentinel':1}
 def file(self,p,d=None):self.calls.append(('file',str(p),d));return d
 def bind(self,p,d,retain=True,gate=False):self.calls.append(('bind',str(p),d,retain,gate));return b'fictional'
 def json(self,p,d=None):self.calls.append(('json',str(p),d));return {'fictional':True}
pool={'schema':'persistent_string_promotion_v11_pool_historical_source_provenance_v1','manifest':static['v5_whole_generation_manifest'],'archive':{'path':str(PurePosixPath(m['V11_POOL_MANIFEST']).parent/'whole-failed-generation.tar.gz'),'sha256':'6080e94cbed49f297ad236c1c3b8fe49aa0fcde57b237719e545982d04d9059c'},'before_source':{'path':m['V11_POOL_BEFORE'],'sha256':m['V11_POOL_OLD']}}
loop={'schema':'persistent_string_promotion_v10_historical_source_provenance_v1','manifest':{'path':m['V10_MANIFEST'],'sha256':'1'*64},'archive':{'path':str(PurePosixPath(m['V10_MANIFEST']).parent/'whole-failed-generation.tar.gz'),'sha256':'2'*64},'before_source':{'path':m['V10_BEFORE_SOURCE'],'sha256':m['V10_OLD_SHA']}}
for mode in ('bound','snapshot'):
 mem=Memory();pv=m['V11PoolHistoricalSourceView'](mem,mode,pool);both=m['V10HistoricalSourceView'](pv,mode,loop)
 both.file(m['V11_POOL_SOURCE'],m['V11_POOL_OLD']);check(mode+' nested old Pool selects retained31b',mem.calls[-1][1:3]==(m['V11_POOL_BEFORE'],m['V11_POOL_OLD']))
 both.file(m['V10_OLD_SOURCE'],m['V10_OLD_SHA']);check(mode+' nested old Loop selects retained5bad',mem.calls[-1][1:3]==(m['V10_BEFORE_SOURCE'],m['V10_OLD_SHA']))
 pv.file(m['V10_OLD_SOURCE'],m['V10_NEW_SHA']);check(mode+' V5 Loop9b stays physical through Pool view',mem.calls[-1][1:3]==(m['V10_OLD_SOURCE'],m['V10_NEW_SHA']))
 for d in (None,m['V11_POOL_NEW'],'0'*64,True):reject(mode+' wrong historical Pool digest '+repr(d),lambda d=d:pv.file(m['V11_POOL_SOURCE'],d))
 reject(mode+' no gate through historical view',lambda:pv.bind(m['V11_POOL_SOURCE'],m['V11_POOL_OLD'],gate=True))
 check(mode+' historical views do not alter physical observations',mem.observations=={'sentinel':1})
reject('unsupported historical reader mode',lambda:m['V11PoolHistoricalSourceView'](Memory(),'fallback',pool))
core=ast.parse(nm['_v11_verify_current_recipe']).body[0]
v10calls=[n for n in ast.walk(core)if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='v10_verify_current_recipe']
check('one frozen V10 verifier through Pool-only historical view',len(v10calls)==1 and ast.unparse(v10calls[0].args[0])=="V11PoolHistoricalSourceView(snapshot, 'snapshot', pool_provenance)")
check('current V6 canonical loop uses unwrapped snapshot',"snapshot.file(ROOT / row['path'], row['sha256'])"in ast.unparse(core))
check('V6 current-plan equations applied',"v11_current_plan(prior, recovery, recipe)"in ast.unparse(core))
# Retained source metadata loaded into explicit in-memory dictionaries. Never
# follow a declared payload map or invoke the actual process scanner.
md=doc(h['V11_FAILURE_METADATA']['path'],h['V11_FAILURE_METADATA']['sha256'])
control_history=doc(h['V11_FAILED_CONTROL_HISTORY']['path'],h['V11_FAILED_CONTROL_HISTORY']['sha256'])
preflight=doc(control_history['prior_preflight']['path'],control_history['prior_preflight']['sha256'])
start=doc(h['V11_FAILED_JOB_ANCHORS']['launch_start']['path'],h['V11_FAILED_JOB_ANCHORS']['launch_start']['sha256'])
receipt=doc(E/'persistent-string-promotion-v5-failure-root-metadata-v1/retained/failed-attempt/receipt.json',h['V11_FAILED_RECEIPT']['sha256'])
docs={h['V11_FAILURE_METADATA']['path']:md,h['V11_FAILED_CONTROL_HISTORY']['path']:control_history,control_history['prior_preflight']['path']:preflight,h['V11_FAILED_JOB_ANCHORS']['launch_start']['path']:start}
class Metadata:
 def __init__(self,values=None):self.values=copy.deepcopy(docs if values is None else values)
 def doc(self,value):return copy.deepcopy(self.values[value['path']])
scanner=read(E/'launch-persistent-string-promotion-actual-v9.py','c56b5ef1ceab031936659f1c95c5d086150a3127f5d7303032e373a3fcfa9a6f').decode()
nodes=[n for n in ast.parse(scanner).body if isinstance(n,ast.FunctionDef)and n.name in {'require','integer','parse_proc_stat'}]
parser={'re':re};exec(compile(ast.Module(body=nodes,type_ignores=[]),'<retained raw-stat parser only>','exec'),parser)
legacy={'parse_proc_stat':parser['parse_proc_stat']}
job={'session_id':73700,'role':'ordinary_proof_or_audit','exit_code':1,'actual_command_count':115,'all_command_receipts_listed':True,'receipt_refs':[{k:x[k]for k in ('path','sha256')}for x in control_history['command_receipts']],'control_pids':list(control_history['new_controls']),**copy.deepcopy(h['V11_FAILED_JOB_ANCHORS'])}
check('five exact failed73700 controls validate from retained raw metadata',h['v11_failed_job_controls'](Metadata(),job,legacy)==[105111,105113,105114,105115,105205])
for pid in job['control_pids']:
 j=copy.deepcopy(job);j['control_pids'].remove(pid);reject('reject missing failed73700 control '+str(pid),lambda j=j:h['v11_failed_job_controls'](Metadata(),j,legacy))
for field in ('pid','ppid','pgrp','start_ticks','raw_stat'):
 changed=copy.deepcopy(docs);row=changed[h['V11_FAILED_CONTROL_HISTORY']['path']]['observed_per_attempt_control_rows'][0]
 row[field]=row[field]+1 if field!='raw_stat'else row[field].replace('105115 (','105116 (',1)
 reject('reject failed73700 altered raw ancestry '+field,lambda changed=changed:h['v11_failed_job_controls'](Metadata(changed),job,legacy))
check('exact65d stopped receipt retains raw -15',h['v11_receipt_exit'](Metadata(),job,h['V11_FAILED_RECEIPT'],receipt)==-15)
for code in (-1,-9,True,False,-15.0,'-15',None):
 rc=copy.deepcopy(receipt);rc['exit_code']=code;reject('reject unsupported receipt exit '+repr(code),lambda rc=rc:h['v11_receipt_exit'](Metadata(),job,h['V11_FAILED_RECEIPT'],rc))
for code in (0,1,127):check('old nonnegative receipt branch '+str(code),h['v11_receipt_exit'](Bomb(),None,None,{'exit_code':code})==code)
g5pf=doc(h['V11_G5_ANCHORS']['preflight']['path'],h['V11_G5_ANCHORS']['preflight']['sha256'])
g5root=static_docs[static['v5_root_actual_review']['path']]
g5receipt=doc(h['V11_G5_ANCHORS']['receipt']['path'],h['V11_G5_ANCHORS']['receipt']['sha256'])
g5job={'control_pids':[109912,109914,109915,109916]}
h['v11_generation5_controls'](g5job,g5pf,g5receipt,g5root,legacy);check('four exact64642 controls and raw identities validate',True)
for pid in g5job['control_pids']:
 j=copy.deepcopy(g5job);j['control_pids'].remove(pid);reject('reject missing64642 control '+str(pid),lambda j=j:h['v11_generation5_controls'](j,g5pf,g5receipt,g5root,legacy))
for field in ('pid','ppid','pgrp','start_ticks','raw_stat'):
 p=copy.deepcopy(g5pf);row=p['launcher_observed_ancestry'][0];row[field]=row[field]+1 if field!='raw_stat'else row[field].replace('109916 (','109917 (',1)
 reject('reject64642 altered raw ancestry '+field,lambda p=p:h['v11_generation5_controls'](g5job,p,g5receipt,g5root,legacy))
check('all original runtime gate fields conserved',h['GATE_KEYS']==set('schema issuer issued_utc one_shot serial_slot_assigned all_intervening_jobs_listed all_command_receipts_listed plan base_plan guard launcher recipe_sha256 expected_request_sha256 concrete_recipe command_argv resource_contract destinations source_root_review source_peer_review input_refs auditor_bundle post_disposition_history fresh_root_absence independent_boundary_review proof_acceptance full_port_complete'.split()))
read(Path(__file__))
result={'schema':'promotion_v11_draft02_independent_component_source_review_v1','reviewer':'gen5_actual_peer_resume','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'component_source_review_passed':True,'blocking_findings':[],'checks':checks,'checks_passed':len(checks),'checked_files':checked,'scope':'Frozen component definitions, V10 conservation, in-memory reader interfaces and nested historical routing, exact retained metadata control identities and rejection cases. No production reader, runtime preparation, process scan, worker/archive execution or payload-map reads. Integrated guard/outer/materializer remains separately reviewable.','production_integration_review_passed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
p=O/'component-review.json'
with p.open('x')as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checks_passed':len(checks),'checked_files':len(checked),'production_integration_review_passed':False,'full_port_complete':False}))
