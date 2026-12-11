from pathlib import Path,PurePosixPath
from types import SimpleNamespace
import ast,copy,hashlib,json
E=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence');A=E/'persistent-string-promotion-generation4-preservation-root-source-v3';B=E/'persistent-string-promotion-generation5-preservation-root-source-v1'
pins={A/'launch.py':'ba2918b90e62f005d1d308470dfb178a32b76b49c274ac04c195fbfec6635939',A/'command-template.json':'339b2864c00660091f5ec522157b3339ff09a50ee1df1d564a04d5629d371b38',B/'launch.py':'aca32de3871608c89ec2b37d5e4040ac984abd77962f9cf27d98d315de99aacf',B/'command-template.json':'543c9a437030a82c007e54e06e988daabde2d621a59e7d9ebd0507cf6a09e8c8'}
raws={}
for p,h in pins.items():
 b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==h;raws[str(p)]=b
old=raws[str(A/'launch.py')].decode();new=raws[str(B/'launch.py')].decode();ot=ast.parse(old);nt=ast.parse(new)
cases=[]
def good(name,call):call();cases.append({'name':name,'expected':'pass','passed':True})
def bad(name,call):
 try:call()
 except (ValueError,RuntimeError,InterruptedError):cases.append({'name':name,'expected':'refusal','passed':True});return
 raise AssertionError('unexpected acceptance '+name)
def check(v,m):
 if not v:raise ValueError(m)
def defs(t):return {n.name:ast.dump(n,include_attributes=False)for n in t.body if isinstance(n,ast.FunctionDef)}
a,b=defs(ot),defs(nt)
good('all seven helper definitions identical',lambda:check(len(a)==8 and set(a)==set(b)and [n for n in a if a[n]!=b[n]]==['main'],'unexpected changed definition'))
changes={'Root serial launch of the reviewed generation5 preservation worker.':'Root serial launch of the reviewed generation4 preservation worker.','evidence/persistent-string-promotion-generation5-preservation-source-v1':'evidence/persistent-string-promotion-generation4-preservation-source-v2','evidence/persistent-string-promotion-generation5-preservation-actual-v1':'evidence/persistent-string-promotion-generation4-preservation-actual-v2','persistent-string-promotion-generation5-preservation-root-source-review-v1.json':'persistent-string-promotion-generation4-preservation-root-source-review-v2.json',466:350,38:29,'complete466/38 history':'complete350/29 history','evidence/persistent-string-promotion-failure-v5':'evidence/persistent-string-promotion-failure-v4','/workspace/.proof-native/persistent-string-promotion-generation5-preservation-jobs-v1':'/workspace/.proof-native/persistent-string-promotion-generation4-preservation-jobs-v2','promotion_generation5_preservation_start_v1':'promotion_generation4_preservation_start_v1','promotion_generation5_preservation_outer_outcome_v1':'promotion_generation4_preservation_outer_outcome_v1','promotion_generation5_preservation_preflight_v1':'promotion_generation4_preservation_preflight_v1'}
seen=[]
class Normalize(ast.NodeTransformer):
 def visit_Constant(self,node):
  if type(node.value)in (str,int)and node.value in changes:seen.append(node.value);return ast.copy_location(ast.Constant(changes[node.value]),node)
  return node
normalized=Normalize().visit(copy.deepcopy(nt))
good('exact twelve allowed literal changes only',lambda:check(len(seen)==12 and len(set(seen))==12 and set(seen)==set(changes),'literal delta changed'))
good('whole module AST otherwise identical',lambda:check(ast.dump(normalized,include_attributes=False)==ast.dump(ot,include_attributes=False),'nonliteral AST delta'))
main=next(n for n in nt.body if isinstance(n,ast.FunctionDef)and n.name=='main');oldmain=next(n for n in ot.body if isinstance(n,ast.FunctionDef)and n.name=='main')
interrupt=next(n for n in ast.walk(main)if isinstance(n,ast.FunctionDef)and n.name=='interrupted');oldinterrupt=next(n for n in ast.walk(oldmain)if isinstance(n,ast.FunctionDef)and n.name=='interrupted')
good('SIGTERM handler AST retained',lambda:check(ast.dump(interrupt,include_attributes=False)==ast.dump(oldinterrupt,include_attributes=False),'handler changed'))
ns={};exec(compile(ast.Module(body=[interrupt],type_ignores=[]),'<pure interrupted handler only>','exec'),ns)
bad('SIGTERM handler raises InterruptedError without real signal',lambda:ns['interrupted'](15,None))
register=next(n for n in ast.walk(main)if isinstance(n,ast.Expr)and isinstance(n.value,ast.Call)and isinstance(n.value.func,ast.Attribute)and isinstance(n.value.func.value,ast.Name)and n.value.func.value.id=='signal'and n.value.func.attr=='signal')
calls=[];fake=SimpleNamespace(SIGTERM=15,signal=lambda *args:calls.append(args));exec(compile(ast.Module(body=[register],type_ignores=[]),'<fake signal registration only>','exec'),{**ns,'signal':fake})
good('retained signal registration binds exact handler',lambda:check(calls==[(15,ns['interrupted'])],'wrong registration'))
run=next(n for n in ast.walk(main)if isinstance(n,ast.Call)and isinstance(n.func,ast.Subscript)and isinstance(n.func.value,ast.Name)and n.func.value.id=='rn'and isinstance(n.func.slice,ast.Constant)and n.func.slice.value=='run')
good('SIGTERM registered before shared runner call',lambda:check(register.lineno<run.lineno,'signal registration late'))
runtext=ast.get_source_segment(new,run)
good('unchanged timeout RSS reserve lock interval dispatch',lambda:check(runtext=="rn['run'](expected,R,J,[Path(p)for p in inputs],outputs,600,2*2**30,7*2**30,lock=Path(policy['lock']),interval=0.1)",'runner policy changed'))
needdef=next(n for n in nt.body if isinstance(n,ast.FunctionDef)and n.name=='need');pure={};exec(compile(ast.Module(body=[needdef],type_ignores=[]),'<pure assertion only>','exec'),pure)
checks=[n for n in ast.walk(main)if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='need']
def predicate(label):return next(n for n in checks if len(n.args)>1 and isinstance(n.args[1],ast.Constant)and n.args[1].value==label)
def testpred(label,env):return eval(compile(ast.Expression(predicate(label)),'<pure selected condition>','eval'),{**pure,**env})
good('exact466/38 history admission',lambda:testpred('complete466/38 history',{'history':{'leaders':[None]*466,'required_absent_pids':list(range(38))}}))
for count,controls in [(465,38),(467,38),(466,37),(466,39)]:bad('wrong history count %d/%d'%(count,controls),lambda count=count,controls=controls:testpred('complete466/38 history',{'history':{'leaders':[None]*count,'required_absent_pids':list(range(controls))}}))
good('resource equality threshold retained',lambda:testpred('fresh resource admission',{'memory':{'effective_headroom_bytes':9*2**30},'disk':2*2**30}))
bad('below9GiB headroom refused',lambda:testpred('fresh resource admission',{'memory':{'effective_headroom_bytes':9*2**30-1},'disk':2*2**30}))
bad('below2GiB disk refused',lambda:testpred('fresh resource admission',{'memory':{'effective_headroom_bytes':9*2**30},'disk':2*2**30-1}))
policy={'lock':'/workspace/.proof-linux/proof.lock','reserve_bytes':7*2**30,'rss_cap_bytes':2*2**30,'sampling_seconds':0.1,'timeout_seconds':600}
good('exact shared archive policy accepted',lambda:testpred('unchanged archive policy',{'policy':policy}))
for key,value in [('lock','/fictional/other.lock'),('reserve_bytes',6*2**30),('rss_cap_bytes',3*2**30),('timeout_seconds',601),('sampling_seconds',1)]:bad('changed policy '+key+' refused',lambda key=key,value=value:testpred('unchanged archive policy',{'policy':{**policy,key:value}}))
good('scanner source pin and fixed selected function names retained',lambda:check("c56b5ef1ceab031936659f1c95c5d086150a3127f5d7303032e373a3fcfa9a6f"in new and "names={'require','integer','utc','parse_proc_stat','validate_leader','scan_groups'}"in new,'scanner selection changed'))
cmd=json.loads(raws[str(B/'command-template.json')]);oldcmd=json.loads(raws[str(A/'command-template.json')]);expected=copy.deepcopy(oldcmd)
expected.update(schema='promotion_generation5_preservation_root_command_template_v1',actual_tool_collection_schema='promotion_generation5_preservation_actual_tool_terminal_collection_v1',outer_outcome_schema='promotion_generation5_preservation_outer_outcome_v1')
expected['argv'][5]=str(B/'launch.py');expected['argv'][6]=pins[B/'launch.py'];expected['argv'][7]='/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-generation5-preservation-root-source-review-v1.json'
good('exact template generation-only delta',lambda:check(cmd==expected,'template delta widened'))
good('inert exact9 argv',lambda:check(len(cmd['argv'])==9 and cmd['argv'][-1]is None and cmd['actual_dispatch_performed_by_template']is False and cmd['proof_acceptance']is False and cmd['full_port_complete']is False,'template active'))
loader=ast.parse(cmd['argv'][4]);rewrite=next(n for n in loader.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Attribute)and isinstance(t.value,ast.Name)and t.value.id=='sys'and t.attr=='argv'for t in n.targets))
args=cmd['argv'][5:];args[-1]='a'*64;sysmock=SimpleNamespace(argv=['-c',*args]);exec(compile(ast.Module(body=[rewrite],type_ignores=[]),'<loader argv rewrite only>','exec'),{'sys':sysmock,'p':args[0]})
good('root review path and digest route to main',lambda:check(sysmock.argv==[str(B/'launch.py'),cmd['argv'][7],'a'*64],'root review argument routing'))
good('fullcollection remains root-owned not inferred from receipt',lambda:check('actual_tool_collection_schema'in cmd and 'direct_tool_terminal_collected'not in new and 'tool_terminal_collection'not in {n.name for n in nt.body if isinstance(n,ast.FunctionDef)},'collection scope changed'))
result={'schema':'generation5_preservation_launcher_source_peer_checks_v1','cases':cases,'passed':len(cases),'positive':sum(c['expected']=='pass'for c in cases),'refusal':sum(c['expected']=='refusal'for c in cases),'checked_source_files':{str(p):h for p,h in pins.items()},'no_actual_launcher_proc_resource_archive_job_or_runtime_read':True,'full_actual_collection_still_required_by_root':True,'proof_acceptance':False,'full_port_complete':False}
print(json.dumps(result,sort_keys=True))
