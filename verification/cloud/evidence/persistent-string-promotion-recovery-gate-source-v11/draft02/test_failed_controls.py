"""Finite retained metadata with fictional readers; no live process or payload reads."""
import ast,copy,datetime,hashlib,json,re
from pathlib import Path
H=Path(__file__).resolve().parent;C=H.parents[2];E=C/'evidence';pins={};checks=[]
def raw(p,h=None):
 p=Path(p);assert p.is_relative_to(C);b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or h==d;pins[str(p)]=d;return b
def load(p,ns):
 nodes=[n for n in ast.parse(raw(p)).body if isinstance(n,(ast.Assign,ast.FunctionDef,ast.ClassDef))]
 exec(compile(ast.Module(body=nodes,type_ignores=[]),str(p),'exec'),ns)
ns={'datetime':datetime,'hashlib':hashlib,'json':json,'re':re,'Path':Path}
load(H.parent/'draft01/recovery_operational_v11.draft.py',ns);load(H/'failed_job_controls.py',ns)
docs={};shas={}
def doc(ref):
 b=raw(ref['path'],ref['sha256']);docs[ref['path']]=json.loads(b);shas[ref['path']]=ref['sha256'];return docs[ref['path']]
hist=doc(ns['V11_FAILED_CONTROL_HISTORY']);doc(ns['V11_FAILURE_METADATA']);doc(hist['prior_preflight']);doc(ns['V11_FAILED_JOB_ANCHORS']['launch_start'])
scan_path=E/'launch-persistent-string-promotion-actual-v9.py';scan=raw(scan_path,'c56b5ef1ceab031936659f1c95c5d086150a3127f5d7303032e373a3fcfa9a6f');names={'require','integer','parse_proc_stat'}
nodes=[n for n in ast.parse(scan).body if isinstance(n,ast.FunctionDef)and n.name in names];assert {n.name for n in nodes}==names
legacy={'re':re};exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pinned pure proc-stat parser>','exec'),legacy)
class Memory:
 def __init__(self):self.docs=copy.deepcopy(docs)
 def doc(self,ref):assert shas[ref['path']]==ref['sha256'];return copy.deepcopy(self.docs[ref['path']])
job={'session_id':73700,'role':'ordinary_proof_or_audit','exit_code':1,'control_pids':hist['new_controls'],
 'receipt_refs':[{k:x[k]for k in ('path','sha256')}for x in hist['command_receipts']],
 'actual_command_count':115,'all_command_receipts_listed':True,**copy.deepcopy(ns['V11_FAILED_JOB_ANCHORS'])}
def reject(name,fn):
 try:fn()
 except (ValueError,KeyError,TypeError):checks.append(name)
 else:raise AssertionError('accepted '+name)
assert ns['v11_failed_job_controls'](Memory(),job,legacy)==[105111,105113,105114,105115,105205];checks.append('exact retainedfive controls pass fictionalreader')
for pid in hist['new_controls']:
 bad=copy.deepcopy(job);bad['control_pids'].remove(pid)
 reject('missingcontrol '+str(pid),lambda:ns['v11_failed_job_controls'](Memory(),bad,legacy))
for key,value in [('session_id',35992),('session_id',True),('exit_code',0),('actual_command_count',114),('all_command_receipts_listed',False),('control_pids',[*hist['new_controls'],599]),('control_pids',list(reversed(hist['new_controls']))),('receipt_refs',list(reversed(job['receipt_refs']))),('launch_start',ns['V11_FAILED_JOB_ANCHORS']['outcome'])]:
 bad=copy.deepcopy(job);bad[key]=value
 reject('changed job '+key+' '+str(value)[:15],lambda:ns['v11_failed_job_controls'](Memory(),bad,legacy))
def mutate_history(name,fn):
 m=Memory();fn(m.docs[ns['V11_FAILED_CONTROL_HISTORY']['path']]);reject(name,lambda:ns['v11_failed_job_controls'](m,job,legacy))
mutate_history('wrong observedstarttick',lambda x:x['observed_per_attempt_control_rows'][0].update(start_ticks=1))
mutate_history('wrong raw parent',lambda x:x['observed_per_attempt_control_rows'][0].update(raw_stat=x['observed_per_attempt_control_rows'][0]['raw_stat'].replace('R 105114 ','R 105113 ',1)))
mutate_history('ancestry gap',lambda x:x['observed_per_attempt_control_rows'].pop())
mutate_history('producer parent forged',lambda x:x['new_leaders'][0].update(ppid=1))
mutate_history('history claimsfreshabsence',lambda x:x.update(fresh_current_absence_observed=True))
mutate_history('history excludesotherexecutor',lambda x:x['excluded_persistent_executor'].update(pid=1))
mutate_history('missingreceiptmetadata',lambda x:x['command_receipts'].pop())
m=Memory();m.docs[ns['V11_FAILURE_METADATA']['path']]['observed_command_parent_pids']=[1];reject('rootmetadata producerparent differs',lambda:ns['v11_failed_job_controls'](m,job,legacy))
m=Memory();m.docs[ns['V11_FAILED_JOB_ANCHORS']['launch_start']['path']]['launcher_pid']=1;reject('launchstart launcher differs',lambda:ns['v11_failed_job_controls'](m,job,legacy))
report={'schema':'promotion_v11_failed_v5_controls_fictional_checks_v1','passed':len(checks),'checks':checks,'checked_source_metadata':pins,
 'scope':'Actual retained finite metadata read; no canonical, native payload, archive or live proc reads. Fictional mutation reader does not model cryptographic security and cannot grant admission. Pure pinned raw-stat parser selected without process operations.',
 'live_process_scan':False,'physical_boundary_prepared':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'failed-controls-fixture-results.json'
with p.open('x')as f:json.dump(report,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'passed':len(checks),'result_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'full_port_complete':False}))
