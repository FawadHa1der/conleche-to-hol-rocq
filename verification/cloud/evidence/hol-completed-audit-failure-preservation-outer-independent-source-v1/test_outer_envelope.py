"""Pure checks of the actual outer outcome AST against the unchanged V3 consumer."""
import ast, base64, copy, datetime, hashlib, json, pathlib, types

ROOT = pathlib.Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
HERE = C / 'evidence/hol-completed-audit-failure-preservation-outer-independent-source-v1'
SOURCE = C / 'evidence/hol-completed-audit-failure-preservation-outer-source-v1/launcher.py'
CONSUMER = C / 'evidence/guard-hol-remaining100-completed-audit-v3.py'
RECIPE = C / 'evidence/hol-completed-audit-failure-preservation-source-v1/launch-recipe.json'
raw = SOURCE.read_bytes(); consumer_raw = CONSUMER.read_bytes(); recipe_raw = RECIPE.read_bytes()
assert hashlib.sha256(consumer_raw).hexdigest() == '78662532b88691c4624dbd4f79e421cf3078fb819d2d102100dd5e5a4738d902'
assert hashlib.sha256(recipe_raw).hexdigest() == '788d47c9663fd9296daaa75315375033a2fd76e71cc3a46f41a91e3e10972281'
tree = ast.parse(raw)
main = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == 'main')
def assignment(name):
    values = [n for n in ast.walk(main) if isinstance(n, ast.Assign)
              and any(isinstance(t, ast.Name) and t.id == name for t in n.targets)]
    assert len(values) == 1
    return compile(ast.Expression(values[0].value), str(SOURCE) + ':' + name, 'eval')
outcome_code = assignment('outcome'); launch_code = assignment('launch')
selected = {'require','integer','exact','timestamp','false_flags','leader','verify_receipt','verify_later_jobs'}
nodes = [n for n in ast.parse(consumer_raw).body if isinstance(n, ast.FunctionDef) and n.name in selected]
assert {n.name for n in nodes} == selected
def same(a,b):
    if type(a) is not type(b): return False
    if type(a) is dict: return a.keys() == b.keys() and all(same(a[k],b[k]) for k in a)
    if type(a) is list: return len(a) == len(b) and all(same(x,y) for x,y in zip(a,b))
    return a == b
def ref(value, name, snapshot):
    path = '/synthetic-only/' + name + '.json'; snapshot[path] = value
    return {'path':path,'sha256':hashlib.sha256(json.dumps(value,sort_keys=True).encode()).hexdigest()}
def reference(snapshot, value):
    assert type(value) is dict and set(value) == {'path','sha256'}
    result = snapshot[value['path']]
    assert value['sha256'] == hashlib.sha256(json.dumps(result,sort_keys=True).encode()).hexdigest()
    return result
ns = {'datetime':datetime,'reference':reference,
      'RUNNER_SHA':'d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'}
exec(compile(ast.Module(body=nodes,type_ignores=[]),'selected-pure-V3-consumer','exec'),ns)
recipe = json.loads(recipe_raw)
def stamp(n): return '2040-01-01T00:00:%02d+00:00' % n
class SyntheticTranscript:
    def __init__(self, exists): self.present = exists
    def exists(self): return self.present
    def __str__(self): return '/synthetic-only/runner-combined-output.bin'
def make(code=0, error=None, has_runner=True, has_receipt=True, payload=b'{}\n', exists=True):
    snapshot = {}
    receipt = {'schema':1,'runner_sha256':ns['RUNNER_SHA'],'scope':'command execution evidence only',
        'exit_code':code,'status':'command_passed_not_proof_accepted' if code == 0 else 'command_failed',
        'failure':None if code == 0 else 'synthetic failure','started_utc':stamp(11),'finished_utc':stamp(19),
        'leader':{'pid':60002,'pgrp':60002,'ppid':60001,'start_ticks':10000,'rss_bytes':0,'state':'S'},
        'proof_acceptance':False,'full_port_complete':False}
    receipt_refs = [ref(receipt,'receipt',snapshot)] if has_receipt else []
    env = {'started':stamp(10),'utc':lambda:stamp(20),'os':types.SimpleNamespace(getpid=lambda:60000),
        'runner':types.SimpleNamespace(pid=60001) if has_runner else None,'runner_code':code if has_runner else None,
        'error':error,'receipt_refs':receipt_refs,'source_ref':{'path':'/synthetic-only/source','sha256':'a'*64},
        'review_ref':{'path':'/synthetic-only/review','sha256':'b'*64},'reference':lambda p,d:{'path':str(p),'sha256':d},
        'RECIPE':'/synthetic-only/recipe','RECIPE_SHA':hashlib.sha256(recipe_raw).hexdigest(),
        'transcript':SyntheticTranscript(exists),'raw':payload,'hashlib':hashlib,'base64':base64,
        'process_identity':lambda pid,h:{'pid':pid,'start_ticks':10001},'h':{},'recipe':recipe,'ROOT':ROOT}
    outcome = eval(outcome_code,env); launch = eval(launch_code,env)
    collection = {'tool':'write_stdin','session_id':50000,'arguments':{'session_id':50000},'recorded_utc':stamp(30),
        'tool_result':{'exit_code':outcome['outer_exit_code'],'chunk_id':'synthetic','wall_time_seconds':0.1,
        'output':json.dumps(outcome,sort_keys=True,separators=(',',':'))+'\n'},
        'proof_acceptance':False,'full_port_complete':False}
    job = {'session_id':50000,'collection':ref(collection,'collection',snapshot),
        'outcome':ref(outcome,'outcome',snapshot),'launch_start':ref(launch,'launch_start',snapshot),
        'receipt_refs':receipt_refs,'all_command_receipts_listed':outcome['all_command_receipts_listed'],
        'unrecorded_child_group_identity':outcome['unrecorded_child_group_identity']}
    return snapshot, job, outcome, launch
def accept(fixture):
    snapshot,job,outcome,launch = fixture; leaders=[];pids=[]
    ns['verify_later_jobs'](snapshot,[job],ns['timestamp'](stamp(0)),leaders,pids,same,json.loads)
    assert len(leaders)==1 and pids == [60000]
    assert launch['command_argv'] == recipe['runner_command_argv'] and len(launch['command_argv']) == 1684
    assert outcome['direct_tool_terminal_collected'] is False and outcome['root_terminal_verification'] is None
def fidelity(outcome, data, exists=True):
    value=outcome['runner_combined_output']
    assert set(value)=={'path','exists','byte_count','sha256','encoding','data'}
    assert value['exists'] is exists and value['encoding']=='base64'
    assert base64.b64decode(value['data'],validate=True)==data
    assert value['byte_count']==len(data) and value['sha256']==hashlib.sha256(data).hexdigest()
checks=[]
def good(name,call): call();checks.append({'name':name,'expected':'pass','passed':True})
def bad(name,call):
    try: call()
    except (AssertionError,KeyError,ValueError,TypeError):
        checks.append({'name':name,'expected':'refusal','passed':True});return
    raise AssertionError('accepted invalid '+name)
good('actual_success_outcome_AST_consumed',lambda:accept(make()))
good('actual_failed_worker_outcome_AST_consumed_without_acceptance',lambda:accept(make(code=1)))
for name,payload in [('empty',b''),('binary_all_bytes',bytes(range(256))),('mixed_order',b'out\nerr\x00out\n'),('large',b'x'*1000000)]:
    good('full_transcript_'+name,lambda p=payload:fidelity(make(payload=p)[2],p))
good('missing_transcript_explicit',lambda:fidelity(make(has_runner=False,has_receipt=False,payload=b'',exists=False)[2],b'',False))
bad('pre_dispatch_zero_command_not_later_job',lambda:accept(make(has_runner=False,has_receipt=False,exists=False,payload=b'')))
bad('unrecorded_child_not_later_job',lambda:accept(make(has_receipt=False)))
def raw_terminal():
    fixture=make();snapshot,job,_,_=fixture
    value=copy.deepcopy(snapshot[job['collection']['path']]);value['tool_result']['output']='{"attempt":"synthetic","status":"command_passed_not_proof_accepted","failure":null}\n'
    job['collection']=ref(value,'collection',snapshot);accept(fixture)
bad('raw_linux_job_terminal_incompatible',raw_terminal)
calls=[n for n in ast.walk(main) if isinstance(n,ast.Call)]
prints=[n for n in ast.walk(tree) if isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id=='print']
saves=[n for n in calls if isinstance(n.func,ast.Name) and n.func.id=='save' and ast.unparse(n.args[0])=="'outer-outcome.json'"]
assert len(prints)==len(saves)==1
good('single_print_same_saved_outcome',lambda: (_ for _ in ()).throw(AssertionError()) if not (
    ast.unparse(prints[0].args[0])=='canonical(outcome)' and ast.unparse(saves[0].args[1])=='outcome'
    and saves[0].lineno<prints[0].lineno) else None)
assert SOURCE.read_bytes()==raw and CONSUMER.read_bytes()==consumer_raw and RECIPE.read_bytes()==recipe_raw
report={'schema':'preservation_outer_independent_actual_AST_envelope_tests_v1','source_sha256':hashlib.sha256(raw).hexdigest(),
    'consumer_sha256':hashlib.sha256(consumer_raw).hexdigest(),'recipe_sha256':hashlib.sha256(recipe_raw).hexdigest(),
    'checks':checks,'positive':sum(x['expected']=='pass' for x in checks),'refusal':sum(x['expected']=='refusal' for x in checks),
    'actual_outer_main_invoked':False,'only_selected_outcome_and_launch_expressions_executed':True,
    'reference_is_synthetic_authenticated_metadata':True,'original_artifact_runtime_process_resource_lock_access':False,
    'proof_acceptance':False,'full_port_complete':False}
with (HERE/'outer-envelope-test-results-v1.json').open('x') as f:json.dump(report,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({k:report[k] for k in ('source_sha256','positive','refusal','actual_outer_main_invoked')}))
