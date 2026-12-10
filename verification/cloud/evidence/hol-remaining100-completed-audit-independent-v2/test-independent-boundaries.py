"""Source-only: mocked main control flow, exact-buffer loaders and pure binder.

No real main, loader, helper, auditor, process scan, lock, binary or resource
provider runs. The extracted main AST is evaluated only with fictional APIs.
"""
from pathlib import Path, PurePosixPath
import ast, copy, hashlib, json, sys, types
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
A=C/'evidence/hol-remaining100-completed-audit-source-v2'
O=C/'evidence/hol-remaining100-completed-audit-independent-v2'
G=C/'evidence/guard-hol-remaining100-completed-audit-v2.py'
source=G.read_text();tree=ast.parse(source)
recipe=json.loads((C/'hol-remaining100-completed-audit-launch-recipe-v2.json').read_bytes())
binder={};exec(compile((A/'bind-launch-template.py').read_bytes(),'<pure-binder>','exec'),binder)
constants={'Path':PurePosixPath}
for n in tree.body:
    if isinstance(n,(ast.Assign,ast.AnnAssign)):exec(compile(ast.Module(body=[n],type_ignores=[]),'<source-constants>','exec'),constants)
main_node=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='main')
main_code=compile(ast.Module(body=[main_node],type_ignores=[]),'<mocked-main-only>','exec')
loader_nodes={k:[n for n in ast.parse(recipe[k+'_command_prefix'][-1]).body if not isinstance(n,(ast.Import,ast.ImportFrom,ast.FunctionDef))] for k in ['guard','runner']}
results=[];blocked=[];BLOCK=True
def audit(event,args):
    if BLOCK and (event in ('open','os.listdir','os.scandir','subprocess.Popen','os.system') or event.startswith('socket.')):
        blocked.append(event);raise RuntimeError('prohibited actual access '+event)
sys.addaudithook(audit)
def record(name,expected,actual,error=None,detail=None):
    results.append(dict(name=name,expected_accept=expected,actual_accept=actual,passed=expected==actual,error=error,detail=detail))
def main_case(mode,expected=False):
    events=[];written={};config={'mode':mode};ctx={'leaders':[{'pid':11,'pgrp':11}],'required_absent_pids':[12]}
    class P(PurePosixPath):
        def resolve(self,strict=True):return P('/fictional/alias') if mode=='output-parent-alias' and self==P(constants['OUT']).parent else self
        def mkdir(self):events.append('mkdir')
    class Parser:
        def __init__(self,**kw):pass
        def add_argument(self,*a,**kw):pass
        def parse_args(self):return types.SimpleNamespace(activation=str(C/'evidence/mock-activation.json') if mode!='activation-outside' else '/fictional/outside',activation_sha256='1'*64)
    class Snapshot:
        files={}
        def __init__(self):events.append('snapshot')
        def file(self,p,h):events.append('snapshot-file')
        def finish(self):
            events.append('finish')
            if mode=='finish-refusal':raise ValueError('fictional changed input')
            return {'fictional':True}
    def regular(p,h):
        events.append('read:'+str(p))
        if mode=='python-hash' and str(p)==str(constants['PYTHON']):raise ValueError('fictional changed interpreter')
        if mode=='helper-hash' and str(p).endswith('hol_remaining100_evidence_v3.py'):raise ValueError('fictional changed helper')
        return ('exact-buffer:'+str(p)).encode()
    def load(buffers):
        events.append('load')
        assert len(buffers)==7 and all(v==('exact-buffer:'+str(C/(n+'.py'))).encode() for n,v in buffers.items())
        return types.SimpleNamespace(Snapshot=Snapshot,same_json=object(),strict_json_loads=object())
    def memory():
        events.append('memory');return {'effective_headroom_bytes':True if mode=='memory-bool' else 9*1024**3-(1 if mode=='memory-low' else 0)}
    def disk(root):
        events.append('disk');return types.SimpleNamespace(free=True if mode=='disk-bool' else 4*1024**3-(1 if mode=='disk-low' else 0))
    class GroupRefusal(Exception):
        report={'errors':['fictional scan error']}
    def scan(leaders):
        events.append('scan');assert leaders==ctx['leaders']
        if mode=='scan-refusal':raise GroupRefusal('fictional scan refusal')
        return {'observations':[{'pid':12 if mode=='known-launcher-live' else 13}]}
    def validate(*args):
        events.append('validate')
        if mode=='activation-refusal':raise ValueError('fictional activation refused')
        return ctx
    def write(p,value):events.append('write:'+P(p).name);written[P(p).name]=value
    def compile_fake(content,filename,kind,**kwargs):
        events.append('compile');assert content==('exact-buffer:'+str(C/'review_hol_remaining100_v3.py')).encode()
        assert kwargs=={'dont_inherit':True,'optimize':0};return content
    def dispatch(content,namespace):events.append('dispatch');assert namespace['__name__']=='__main__'
    flags=types.SimpleNamespace(isolated=1,ignore_environment=1,no_user_site=1,optimize=0)
    if mode in ('isolated','ignore_environment','no_user_site'):setattr(flags,mode,0)
    if mode=='optimize':flags.optimize=1
    fake_sys=types.SimpleNamespace(flags=flags,dont_write_bytecode=mode!='bytecode',executable=str(constants['PYTHON']) if mode!='interpreter' else '/fictional/python',modules={'linux_job':types.SimpleNamespace(memory_sample=memory)})
    environment={'DYLD_INSERT_LIBRARIES':'fictional'} if mode=='override' else {}
    env={k:P(v) if isinstance(v,PurePosixPath) else v for k,v in constants.items() if k!='__builtins__'}
    env.update(Path=P,argparse=types.SimpleNamespace(ArgumentParser=Parser),__doc__='mock only',sys=fake_sys,
       require=binder['require'],regular_bytes=regular,load_pure_buffers=load,
       os=types.SimpleNamespace(environ=environment,path=types.SimpleNamespace(lexists=lambda p:mode=='output-exists')),
       reference=lambda *a:{},validate_activation=validate,
       datetime=types.SimpleNamespace(datetime=types.SimpleNamespace(now=lambda tz:None),timezone=types.SimpleNamespace(utc=None)),
       shutil=types.SimpleNamespace(disk_usage=disk),scan_groups=scan,write_record=write,utc=lambda:'fictional',
       GroupScanRefusal=GroupRefusal,compile=compile_fake,exec=dispatch)
    exec(main_code,env)
    try:env['main']();accepted=True;error=None
    except Exception as e:accepted=False;error=type(e).__name__+': '+str(e)
    good=(accepted==expected)
    if accepted:
        ordered=['load','mkdir','snapshot','validate','finish','memory','disk','scan','write:admission.json','compile','dispatch']
        good=good and [events.index(x) for x in ordered]==sorted(events.index(x) for x in ordered)
        good=good and events[-1]=='dispatch' and written['admission.json']['proof_acceptance'] is False
    else:
        good=good and 'dispatch' not in events and 'write:admission.json' not in events
        if mode=='finish-refusal':good=good and 'memory' not in events and 'scan' not in events
        if mode in ('python-hash','helper-hash','override','interpreter','isolated','ignore_environment','no_user_site','optimize','bytecode'):good=good and 'load' not in events
        if mode=='scan-refusal':good=good and written['guard-failure.json']['prior_group_scan']==GroupRefusal.report
    record('mocked main '+mode,True,good,error,events)
for mode in ['pass','isolated','ignore_environment','no_user_site','optimize','bytecode','interpreter','override','python-hash','helper-hash','output-exists','output-parent-alias','activation-outside','activation-refusal','finish-refusal','memory-low','memory-bool','disk-low','disk-bool','scan-refusal','known-launcher-live']:
    main_case(mode,mode=='pass')

def bindings():
    paths={k:str(C/'evidence'/('mock-'+k+'.json')) for k in ['root_activation','root_recovery_certificate','root_source_review','independent_recovery_review','producer_result','producer_ledger']}
    for k in ['root_recovery_certificate','producer_result','producer_ledger']:
        paths[k]=recipe['late_binding_contract'][('recovery_certificate' if k=='root_recovery_certificate' else k)+'_path']
    b={k:{'path':p,'sha256':'1'*64} for k,p in paths.items()};refs=[{'path':'/fictional/receipt-'+str(i),'sha256':'2'*64} for i in range(106)]
    b.update(ordered_receipt_refs=refs,late_bound_input_pins={**{p:'1'*64 for p in paths.values()},**{r['path']:r['sha256'] for r in refs},recipe['recipe_path']:'3'*64})
    return b
def binding_case(name,mutate,expected=False):
    b=bindings();mutate(b)
    try:
        result=binder['instantiate'](recipe,b);accepted=result['execution_authorization'] is False and result['launchable'] is False
        error=None
    except Exception as e:accepted=False;error=type(e).__name__+': '+str(e)
    record('binder '+name,expected,accepted,error)
binding_case('all bindings still inert',lambda b:None,True)
for path in ['/fictional/../escape','/fictional//noncanonical','/fictional/./dot','relative','/fictional/trailing/']:
    binding_case('noncanonical late path '+path,lambda b,p=path:b['late_bound_input_pins'].__setitem__(p,'4'*64))
for key in ['root_activation','root_recovery_certificate','root_source_review','independent_recovery_review','producer_result','producer_ledger']:
    binding_case('descriptor extra field '+key,lambda b,k=key:b[k].__setitem__('authority',True))
binding_case('uppercase digest',lambda b:b['late_bound_input_pins'].__setitem__('/fictional/x','A'*64))
binding_case('boolean digest',lambda b:b['late_bound_input_pins'].__setitem__('/fictional/x',True))
binding_case('106 receipts in wrong container',lambda b:b.__setitem__('ordered_receipt_refs',tuple(b['ordered_receipt_refs'])))
binding_case('receipt descriptor missing SHA',lambda b:b['ordered_receipt_refs'][54].pop('sha256'))

for kind in ['runner','guard']:
    for mode in ['python-hash','LD_PRELOAD','DYLD_INSERT_LIBRARIES','GLIBC_TUNABLES','OCAMLRUNPARAM','COQPATH','ROCQPATH','PYTHONOPTIMIZE']:
        calls=[];target=recipe[kind]
        class P(PurePosixPath):
            def resolve(self,strict=True):return self
        def read(p,h):
            calls.append(('read',str(p)))
            if mode=='python-hash':raise ValueError('fictional interpreter hash mismatch')
            return b'fictional buffer'
        def dispatch(*a):calls.append(('dispatch',))
        fs=types.SimpleNamespace(flags=types.SimpleNamespace(isolated=1,ignore_environment=1,no_user_site=1,optimize=0),dont_write_bytecode=True,executable=recipe['python']['path'])
        ns={'Path':P,'sys':fs,'os':types.SimpleNamespace(environ={} if mode=='python-hash' else {mode:'fictional'}),'require':binder['require'],'regular_bytes':read,'compile':lambda *a,**k:b'fictional buffer','exec':dispatch}
        try:exec(compile(ast.Module(body=loader_nodes[kind],type_ignores=[]),'<mock loader>','exec'),ns);accepted=True;error=None
        except Exception as e:accepted=False;error=type(e).__name__+': '+str(e)
        record(kind+' loader refuses '+mode,False,accepted or ('dispatch',) in calls,error,calls)
BLOCK=False
out=O/'independent-boundaries';out.mkdir(exist_ok=False)
report={'schema':'hol_remaining100_completed_audit_independent_boundary_tests_v2','cases':len(results),'passed':sum(x['passed'] for x in results),'results':results,'guard_sha256':hashlib.sha256(source.encode()).hexdigest(),'all_runtime_apis_fictional':True,'actual_guard_main_loader_runner_helper_or_auditor_executed':False,'prohibited_access_attempts':blocked,'proof_acceptance':False,'full_port_complete':False}
(out/'result.json').open('x').write(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({k:report[k] for k in ['cases','passed','guard_sha256','prohibited_access_attempts']}))
if report['passed']!=report['cases'] or blocked:raise SystemExit(1)
