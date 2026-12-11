from pathlib import Path,PurePosixPath
import ast,copy,hashlib,json
E=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence')
P=E/'persistent-string-promotion-generation5-preservation-source-v1/worker.py';OLD=E/'persistent-string-promotion-generation4-preservation-source-v2/worker.py'
PINS={str(P):'19e8e4ae57b7e973a2f38f4409fcae19938413f793669d0a50cb1d0a79df736a',str(OLD):'08c99863cd63ea8039f6e55cb6ae6a8022cbf4ac1996804869d6872de5037d89'}
mains={}
for p,h in PINS.items():
 raw=Path(p).read_bytes();assert hashlib.sha256(raw).hexdigest()==h
 mains[p]=next(n for n in ast.parse(raw).body if isinstance(n,ast.FunctionDef)and n.name=='main')
main=mains[str(P)];old=mains[str(OLD)];cases=[]
def record(name,want,actual):
 assert actual is want,name
 cases.append({'name':name,'expected':'pass'if want else'refusal','passed':True})
def label(n):
 if isinstance(n,ast.Expr)and isinstance(n.value,ast.Call)and len(n.value.args)>1 and isinstance(n.value.args[-1],ast.Constant):return n.value.args[-1].value
 if isinstance(n,ast.Assign)and any(isinstance(x,ast.Name)and x.id=='report'for x in n.targets):return 'manifest current-failure fields'
 return None
changed=[label(b)for a,b in zip(old.body,main.body)if ast.dump(a,include_attributes=False)!=ast.dump(b,include_attributes=False)]
expected=['complete fixed actual tool returns','wrong terminal generation','retained prior scan differs; not fresh absence','fixed complete derived history scope','complete failed command inventory','unexpected supervised wall-time failure','marker boundary differs','complete failed generation census','manifest current-failure fields']
record('only nine current-failure top-level predicates/manifest statements changed',True,len(old.body)==len(main.body)and changed==expected)
record('archive/readback and all other main statements unchanged',True,all(ast.dump(a,include_attributes=False)==ast.dump(b,include_attributes=False)for a,b in zip(old.body,main.body)if label(b)not in expected))
conditions={label(n):n.value.args[0]for n in main.body if isinstance(n,ast.Expr)and isinstance(n.value,ast.Call)and isinstance(n.value.func,ast.Name)and n.value.func.id in ('need','require')and label(n)}
CHUNKS=['553b84','984e11','e6968e','2869e3','caf272','b973e1','e3f27c','ce38a1','d85c22','6e8529','cc03ef','29e5a5','3e57c1','8642d8','30a9ee','136ccb','29ac59','65f5d9','9d0631','b0f3c5']
EMPTY='e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855'
def fixture():
 result={'status':'not_passed','commands':[{'label':'fictional'}for _ in range(114)]+[{'label':'compile_AguaLArenaPoolCopy0'}]}
 receipt={'status':'resource_stopped','exit_code':-15,'failure':'RuntimeError: wall time cap','elapsed_seconds':300.10398433799855,'policy':{'timeout_seconds':300,'rss_cap_bytes':4*2**30,'reserve_bytes':7*2**30},'stop_action':[{'pid':105627,'signal':15,'start_ticks':3927349}]}
 collection={'session_id':73700,'start':{'tool_result':{'chunk_id':CHUNKS[0]}},'collections':[{'tool_result':{'chunk_id':c}}for c in CHUNKS[1:]]}
 outcome={'schema':'persistent_string_promotion_recovery_outer_outcome_v7','status':'producer_failed','outer_exit_code':1,'producer_exit_code':1}
 markers=[{'kind':'compiled'}for _ in range(112)]+[{'kind':'reused_partial_certificate'}for _ in range(577)]
 return {'result':result,'receipt':receipt,'collection':collection,'outcome':outcome,'markers':markers,'FAILED':PurePosixPath('/fictional/receipt.json'),'log_hash':EMPTY}
def evaluate(condition,values):
 values=dict(values)
 def fictional_hash(p):
  assert p==PurePosixPath('/fictional/command.log'),'unexpected mocked hash path'
  return values['log_hash']
 values['sha']=fictional_hash
 return bool(eval(compile(ast.Expression(conditions[condition]),'<selected main condition only>','eval'),values))
def case(name,condition,want=True,mutate=None):
 f=fixture()
 if mutate:mutate(f)
 record(name,want,evaluate(condition,f))
case('outer exit1 and producer exit1 remain exact','exact failed producer outcome')
case('raw resource_stopped and negative15 accepted without rewriting','wrong terminal generation')
case('raw negative15 does not become outer exit','exact failed producer outcome',False,lambda f:f['outcome'].__setitem__('outer_exit_code',-15))
case('outer1 is not accepted as raw receipt exit','wrong terminal generation',False,lambda f:f['receipt'].__setitem__('exit_code',1))
case('raw124 timeout shorthand refused','wrong terminal generation',False,lambda f:f['receipt'].__setitem__('exit_code',124))
case('raw command_failed shorthand refused','wrong terminal generation',False,lambda f:f['receipt'].__setitem__('status','command_failed'))
case('exact300.10398433799855 policy TERM and empty-log digest','unexpected supervised wall-time failure')
for name,key,value in [('wrong failure reason','failure','RuntimeError: RSS cap'),('rounded elapsed','elapsed_seconds',300.104),('wrong elapsed','elapsed_seconds',300),('TERM action omitted','stop_action',[]),('second TERM action','stop_action',[{'pid':105627,'signal':15,'start_ticks':3927349}]*2),('wrong PID','stop_action',[{'pid':105628,'signal':15,'start_ticks':3927349}]),('wrong ticks','stop_action',[{'pid':105627,'signal':15,'start_ticks':3927350}]),('SIGKILL instead of TERM','stop_action',[{'pid':105627,'signal':9,'start_ticks':3927349}])]:
 case(name+' refused','unexpected supervised wall-time failure',False,lambda f,key=key,value=value:f['receipt'].__setitem__(key,value))
for key,value in [('timeout_seconds',600),('rss_cap_bytes',2*2**30),('reserve_bytes',6*2**30)]:case('wrong proof-job '+key+' refused','unexpected supervised wall-time failure',False,lambda f,key=key,value=value:f['receipt']['policy'].__setitem__(key,value))
case('nonempty log digest refused','unexpected supervised wall-time failure',False,lambda f:f.__setitem__('log_hash',hashlib.sha256(b'fictional diagnostic').hexdigest()))
case('exact20 chunk vector and73700 session','complete fixed actual tool returns')
case('wrong session refused','complete fixed actual tool returns',False,lambda f:f['collection'].__setitem__('session_id',35992))
case('missing final chunk refused','complete fixed actual tool returns',False,lambda f:f['collection']['collections'].pop())
case('missing first poll refused','complete fixed actual tool returns',False,lambda f:f['collection']['collections'].pop(0))
case('duplicate chunk refused','complete fixed actual tool returns',False,lambda f:f['collection']['collections'].append(copy.deepcopy(f['collection']['collections'][-1])))
case('swapped chunks refused','complete fixed actual tool returns',False,lambda f:f['collection']['collections'].__setitem__(slice(0,2),list(reversed(f['collection']['collections'][:2]))))
case('wrong chunk ID refused','complete fixed actual tool returns',False,lambda f:f['collection']['collections'][-1]['tool_result'].__setitem__('chunk_id','fictional'))
case('all115 command receipts end with Copy0','complete failed command inventory')
case('missing command refused','complete failed command inventory',False,lambda f:f['result']['commands'].pop(0))
case('old Loop failure label refused','complete failed command inventory',False,lambda f:f['result']['commands'][-1].__setitem__('label','compile_AguaLArenaPoolCopy0Loop'))
case('marker689 equals577 reused plus112 fresh','marker boundary differs')
case('missing fresh marker refused','marker boundary differs',False,lambda f:f['markers'].pop(0))
case('fresh/reuse substitution refused','marker boundary differs',False,lambda f:f['markers'][0].__setitem__('kind','reused_partial_certificate'))
case('extra reused marker refused','marker boundary differs',False,lambda f:f['markers'].append({'kind':'reused_partial_certificate'}))
# Verify full collected-terminal validation still precedes generation-specific IDs.
validator=next(i for i,n in enumerate(main.body)if isinstance(n,ast.Expr)and isinstance(n.value,ast.Call)and isinstance(n.value.func,ast.Name)and n.value.func.id=='validate_failed_collection')
vector=next(i for i,n in enumerate(main.body)if label(n)=='complete fixed actual tool returns')
record('unchanged full collection validator runs before exact20-vector check',True,validator<vector)
report=next(n.value for n in main.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='report'for t in n.targets));fields={k.value:v for k,v in zip(report.keys,report.values)}
record('manifest retains outer1 and689/577/112',True,all(isinstance(fields[k],ast.Constant)and fields[k].value==v for k,v in [('outer_session',73700),('outer_exit_code',1),('successful_markers',689),('original_partial_reuse',577),('fresh_compiles',112)]))
record('manifest explicitly records no diagnostic source line and raw negative15',True,isinstance(fields['failure'],ast.Constant)and fields['failure'].value=='compile690 AguaLArenaPoolCopy0.v: supervised300s wall-time cap; command exit-15, no diagnostic source line')
record('manifest proof/origin/full flags remain false',True,all(isinstance(fields[k],ast.Constant)and fields[k].value is False for k in ('kernel_executed','usable_as_origin','proof_acceptance','full_port_complete','fresh_absence_claimed_by_worker')))
result={'schema':'generation5_worker_timeout_predicate_peer_checks_v1','passed':len(cases),'positive':sum(c['expected']=='pass'for c in cases),'refusal':sum(c['expected']=='refusal'for c in cases),'cases':cases,'checked_source_files':PINS,'only_main_AST_inspected':True,'fake_hash_callback_uses_no_files':True,'actual_metadata_payload_main_helper_archive_or_process_invocation':False,'proof_acceptance':False,'full_port_complete':False}
print(json.dumps(result,sort_keys=True))
