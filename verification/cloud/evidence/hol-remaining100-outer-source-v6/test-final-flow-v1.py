"""AST-only mocked preflight/main; no actual launcher import or external operations."""
import ast,copy,datetime,hashlib,json,math,os,re,sys
from pathlib import Path
from types import SimpleNamespace
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');E=C/'evidence/hol-remaining100-outer-source-v6';P=C/'evidence/launch-hol-remaining100-actual-v6.py'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def blocked(event,args):
 if event in ('subprocess.Popen','os.system','os.fork','fcntl.flock'):raise AssertionError('process/lock forbidden')
 if event=='open'and isinstance(args[0],(str,bytes))and os.fsdecode(args[0]).startswith(('/workspace/.proof-native','/workspace/.proof-linux','/proc/')):raise AssertionError('actual state read forbidden')
sys.addaudithook(blocked)
text=P.read_text();tree=ast.parse(text);snapshot_tree=ast.parse((C/'hol_remaining100_snapshot_v2.py').read_text())
selected={'require','integer','utc','timestamp','optimization_guard','GroupScanRefusal','preflight','main','false_flags'}
nodes=[n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name in selected]+[n for n in snapshot_tree.body if isinstance(n,ast.FunctionDef)and n.name in ('same_json','strict_json_loads')]
planpath=C/'remaining100-outer-launch-candidate-v6.json';plan=json.loads(planpath.read_text());producer_path=C/'remaining100-linux-plan-v3.json';producer=json.loads(producer_path.read_text())
review=json.loads(Path(plan['root_review']['path']).read_text());prior_review=json.loads(Path(plan['resource_basis_root_review']['path']).read_text())
observations=json.loads((C/'evidence/hol-remaining100-source-v1/interpreter-chain.json').read_text())
base_records={str(planpath):plan,str(producer_path):producer,plan['root_review']['path']:review,plan['resource_basis_root_review']['path']:prior_review,str(C/'evidence/hol-remaining100-source-v1/interpreter-chain.json'):observations}
class FP:
 def __init__(self,p):self.p=p
 def resolve(self,strict=True):return Path(plan['python']['resolved_path'])
def fakepath(p):return FP(p)if str(p)in (plan['python']['resolved_path'],plan['python']['which_path'])else Path(p)
class Snap:
 def __init__(self,rows=None):self.rows=copy.deepcopy(base_records if rows is None else rows);self.files={};self.closed=False;self.calls=[]
 def json(self,p,d=None):assert not self.closed;self.calls.append(('json',str(p)));return copy.deepcopy(self.rows[str(p)])
 def file(self,p,d=None):assert not self.closed;self.files[str(p)]=d;self.calls.append(('file',str(p)))
 def bind(self,p):assert not self.closed;self.calls.append(('bind',str(p)));return p,p
 def read(self,p,d=None):
  assert not self.closed
  row=next(r for r in observations['selected_executables']if r['supplied_path']==p);return (row['shebang']+'\nFICTIONAL').encode()
 def finish(self):self.closed=True;events.append('finish');return {'fictional':True}
cases=[];events=[]
ns=dict(Path=fakepath,ROOT=C.parent.parent,CLOUD=C,PLAN=planpath,PLAN_SHA=sha(planpath),BUILD=Path(plan['build_dir']),EVIDENCE=Path(plan['evidence_dir']),LOG=Path(plan['outer_log']),OUT=Path(plan['outer_evidence_dir']),__file__=str(P),json=json,math=math,datetime=datetime,re=re)
exec(compile(ast.Module(body=nodes,type_ignores=[]),str(P),'exec'),ns)
ns.update(os=SimpleNamespace(environ={},getpid=lambda:123),sys=SimpleNamespace(flags=SimpleNamespace(optimize=0),executable=plan['python']['resolved_path']),contract=SimpleNamespace(load_contract=lambda s:{'sources':[]},check_tool_identities=lambda s,d:None),linux_job=SimpleNamespace(DEFAULT_LOCK=Path('/workspace/.proof-linux/proof.lock'),memory_sample=lambda:{'effective_headroom_bytes':8*1024**3}),shutil=SimpleNamespace(which=lambda *a,**kw:plan['python']['which_path'],disk_usage=lambda p:SimpleNamespace(free=4*1024**3)),fresh=lambda p:events.append('fresh'),predecessors=lambda *a:{'fictional':True},root_scheduling_gate=lambda *a:{'leaders':[],'required_absent_pids':[321]})
def scan(leaders):events.append('scan');return {'observations':[{'pid':123}],'members':[],'errors':[],'disappeared':[]}
ns['scan_groups']=scan
# Final flow must close all evidence before a fresh process observation.
s=Snap();result=ns['preflight'](s,'FICTIONAL','a'*64);assert events[-2:]==['finish','scan'];assert result[2]['current_full_toolchain_reauthentication_delegated_to_reviewed_V3_producer']is True;cases.append({'case':'mocked-final-order','passed':True})
def refuse(label,fn):
 try:fn()
 except (ValueError,KeyError,TypeError,RuntimeError):cases.append({'case':label,'rejected':True});return
 raise RuntimeError('accepted malformed flow: '+label)
for label,path,keys,value in [('root-count',plan['root_review']['path'],['checked_inputs'],188),('root-source-pass',plan['root_review']['path'],['source_review_passed'],False),('root-byte-observation',plan['root_review']['path'],['current_installed_payloads_rehashed'],True),('resource-approval',plan['resource_basis_root_review']['path'],['resource_proposal_approved'],False),('producer-argv',str(producer_path),['launch_argv'],[]),('producer-build',str(producer_path),['build_dir'],'/tmp/wrong')]:
 rows=copy.deepcopy(base_records);target=rows[path]
 for key in keys[:-1]:target=target[key]
 target[keys[-1]]=value;refuse(label,lambda rows=rows:ns['preflight'](Snap(rows),'FICTIONAL','a'*64))
for name in ('COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM','GLIBC_TUNABLES','PYTHONOPTIMIZE','PYTHONPATH','PYTHONHOME','PYTHONSTARTUP','LD_PRELOAD','DYLD_INSERT_LIBRARIES'):
 ns['os'].environ={name:'unexpected'};refuse('environment-'+name,lambda:ns['preflight'](Snap(),'FICTIONAL','a'*64))
ns['os'].environ={}
for value in (8*1024**3-1,True,8.0*1024**3):
 ns['linux_job'].memory_sample=lambda value=value:{'effective_headroom_bytes':value};refuse('memory-'+str(value),lambda:ns['preflight'](Snap(),'FICTIONAL','a'*64))
ns['linux_job'].memory_sample=lambda:{'effective_headroom_bytes':8*1024**3}
for value in (4*1024**3-1,True,4.0*1024**3):
 ns['shutil'].disk_usage=lambda p,value=value:SimpleNamespace(free=value);refuse('disk-'+str(value),lambda:ns['preflight'](Snap(),'FICTIONAL','a'*64))
ns['shutil'].disk_usage=lambda p:SimpleNamespace(free=4*1024**3)
ns['scan_groups']=lambda leaders:{'observations':[{'pid':321}],'errors':[],'members':[],'disappeared':[]}
try:ns['preflight'](Snap(),'FICTIONAL','a'*64)
except ns['GroupScanRefusal']as error:assert error.report['errors']==[{'error':'prior launcher PID remains'}];cases.append({'case':'prior-launcher-scan-retained','rejected':True})
else:raise RuntimeError('prior launcher accepted')
# Mock entire main boundary with an exact malformed scan carrying the raw text.
report={'started_utc':'FICTIONAL','finished_utc':'FICTIONAL','observations':[],'errors':[{'raw_stat':'999 (fake) UNKNOWN','raw_type':'str'}],'disappeared':[101],'members':[]}
recorded={};child_calls=[]
class Parser:
 def add_argument(self,*a,**kw):pass
 def parse_args(self):return SimpleNamespace(root_scheduling_gate='FICTIONAL',root_scheduling_gate_sha256='a'*64)
class Out:
 def mkdir(self):events.append('mock-out-mkdir')
def prefail(*a):raise ns['GroupScanRefusal'](copy.deepcopy(report))
ns.update(argparse=SimpleNamespace(ArgumentParser=Parser),OUT=Out(),Snapshot=Snap,preflight=prefail,save=lambda n,v:recorded.__setitem__(n,v),subprocess=SimpleNamespace(call=lambda *a,**kw:child_calls.append(a)),traceback=SimpleNamespace(format_exc=lambda:'FICTIONAL traceback'))
try:ns['main']()
except SystemExit as exc:assert exc.code==1
else:raise RuntimeError('main did not stop')
assert recorded['launch-failure.json']['prior_group_scan']==report and child_calls==[]
assert recorded['outer-outcome.json']['producer_exit_code']is None and recorded['outer-outcome.json']['outer_exit_code']==1
cases.append({'case':'main-retains-refused-raw-scan-and-never-starts-child','rejected':True})
print(json.dumps({'schema':'hol_outer_v6_mocked_flow_v1','source_sha256':sha(P),'plan_sha256':sha(planpath),'cases':cases,'count':len(cases),'actual_launcher_import_or_execution':False,'actual_process_or_lock':False,'actual_prefix_or_build_read':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
