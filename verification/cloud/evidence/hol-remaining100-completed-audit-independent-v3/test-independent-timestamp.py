"""Actual repository metadata + selected pure timestamp validators only."""
from pathlib import Path
import ast,builtins,copy,datetime,hashlib,json,re
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
O=C/'evidence/hol-remaining100-completed-audit-independent-v3'
old=(C/'evidence/guard-hol-remaining100-completed-audit-v2.py').read_bytes()
new=(C/'evidence/guard-hol-remaining100-completed-audit-v3.py').read_bytes()
raw=(C/'evidence/hol-remaining100-reconnect-v1/tool-recovery-observations.json').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='b597595babb623ec5299c5572f1f1168b3bfed845bd0eb1cac09f6c9d6b2e356'
actual=json.loads(raw);results=[];blocked=[]
def forbid(*a,**k):blocked.append('forbidden operation');raise AssertionError('no I/O or runtime calls')
safe=dict(vars(builtins))
for k in ['open','compile','exec','eval','__import__']:safe[k]=forbid
selected={'require','exact','timestamp','false_flags','validate_missing_collection','missing_collection_timestamp'}
def namespace(source):
    ns={'__builtins__':safe,'datetime':datetime,'re':re}
    nodes=[n for n in ast.parse(source).body if isinstance(n,ast.FunctionDef) and n.name in selected]
    exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pure-source-functions>','exec'),ns);return ns
before=namespace(old);after=namespace(new)
def same(a,b):
    if type(a) is not type(b):return False
    if type(a) is dict:return a.keys()==b.keys() and all(same(a[k],b[k]) for k in a)
    if type(a) is list:return len(a)==len(b) and all(same(x,y) for x,y in zip(a,b))
    return a==b
def case(name,mutate=lambda v:None,expect=False):
    v=copy.deepcopy(actual);mutate(v)
    try:result=after['validate_missing_collection'](v,same);accepted=True;error=None
    except (ValueError,TypeError,KeyError) as e:accepted=False;error=type(e).__name__+': '+str(e)
    results.append({'name':name,'expected_accept':expect,'actual_accept':accepted,'passed':expect==accepted,'error':error})
case('exact original closed metadata accepted',expect=True)
for field in ['original_session_id','direct_tool_terminal_collected','parent_exit_reobserved','proof_acceptance','full_port_complete']:
    case('typed metadata refuses '+field,lambda v,k=field:v.__setitem__(k,True))
for field,value in [('tool','exec_command'),('arguments',{'session_id':42729,'chars':'','yield_time_ms':True,'max_output_tokens':2000}),('result',{'exit_code':0})]:
    case('retrieval refuses '+field,lambda v,k=field,x=value:v['session_retrieval'].__setitem__(k,x))
case('retrieval refuses extra authority',lambda v:v['session_retrieval'].__setitem__('terminal',True))
case('closed metadata refuses new acceptance field',lambda v:v.__setitem__('compiler_admission',True))
for key in actual:case('closed metadata missing '+key,lambda v,k=key:v.pop(k))
for value in ['0001-01-01 00:00:00 UTC','9999-12-31 23:59:59 UTC','2000-02-29 12:00:00 UTC']:
    case('valid calendar boundary '+value,lambda v,x=value:v.__setitem__('recorded_utc',x),True)
for value in ['1900-02-29 12:00:00 UTC','2026-04-31 13:53:49 UTC','2026-12-10\t13:53:49 UTC','2026-12-10 13:53:49\u00a0UTC','2026-12-10 13:53:49 UTC\r\n','2026-12-10 13:53:49 UTC\x00','٢٠٢٦-12-10 13:53:49 UTC','2026-１２-10 13:53:49 UTC','2026-12-10 13:53:49 +00:00','2026-12-10T13:53:49Z','2026-12-10 13:53:49 UTC UTC']:
    case('strict actual field refusal '+repr(value),lambda v,x=value:v.__setitem__('recorded_utc',x))
for value in ['2026-12-10T13:53:49Z','2026-12-10T13:53:49.125+00:00','2026-12-10 13:53:49+00:00','2026-12-10 13:53:49 UTC','2026-12-10T13:53:49+01:00',None,True]:
    def outcome(ns):
        try:return ('return',ns['timestamp'](value).isoformat())
        except (ValueError,TypeError) as e:return ('error',type(e).__name__,str(e))
    results.append({'name':'global ISO behavior remains identical '+repr(value),'passed':outcome(before)==outcome(after)})
of={n.name:n for n in ast.parse(old).body if isinstance(n,ast.FunctionDef)}
nf={n.name:n for n in ast.parse(new).body if isinstance(n,ast.FunctionDef)}
results.append({'name':'global ISO function byte-identical','passed':ast.get_source_segment(old.decode(),of['timestamp'])==ast.get_source_segment(new.decode(),nf['timestamp'])})
callers=[n.name for n in nf.values() if any(isinstance(x,ast.Call) and isinstance(x.func,ast.Name) and x.func.id=='missing_collection_timestamp' for x in ast.walk(n))]
results.append({'name':'new parser only called by missing record validator','passed':callers==['validate_missing_collection']})
assert not blocked
report={'schema':'hol_remaining100_v3_independent_actual_timestamp_tests','cases':len(results),'passed':sum(r['passed'] for r in results),'results':results,'actual_record_sha256':hashlib.sha256(raw).hexdigest(),'forbidden_operation_attempts':blocked,'original_artifacts_or_runtime_providers_accessed':False,'proof_acceptance':False,'full_port_complete':False}
(O/'independent-timestamp-result.json').open('x').write(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({k:report[k] for k in ['cases','passed','forbidden_operation_attempts']}))
if report['cases']!=report['passed']:raise SystemExit(1)
