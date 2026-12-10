"""Fictional APIs only: extracted wrapper control flow and loader boundaries.

No real wrapper main, loader, subprocess, process identity, original input or
resource provider runs. All source reads happen before the no-I/O audit hook.
"""
from pathlib import Path, PurePosixPath
import ast,base64,copy,datetime,hashlib,json,sys,types
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
A=C/'evidence/hol-remaining100-completed-audit-outer-source-v2'
O=C/'evidence/hol-remaining100-completed-audit-independent-v3'
source=(A/'launcher.py').read_bytes();tree=ast.parse(source)
loader=(A/'outer-exact-buffer-loader.py').read_bytes();ltree=ast.parse(loader)
recipe=json.loads((C/'hol-remaining100-completed-audit-launch-recipe-v3.json').read_bytes())
binder_bytes=(C/'evidence/hol-remaining100-completed-audit-source-v3/bind-launch-template.py').read_bytes()
guard_source=(C/'evidence/guard-hol-remaining100-completed-audit-v3.py').read_bytes()
names={'require','canonical','strict_json','validate_outer_review','validate_guard_review','validate_activation','make_outcome','main'}
nodes=[n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name in names or isinstance(n,ast.Assign)]
code=compile(ast.Module(body=nodes,type_ignores=[]),'<fictional-wrapper-main-AST>','exec')
loadercode=compile(ast.Module(body=[n for n in ltree.body if not isinstance(n,(ast.Import,ast.ImportFrom,ast.FunctionDef))],type_ignores=[]),'<fictional-loader-AST>','exec')
results=[];blocked=[];BLOCK=True
def hook(event,args):
    if BLOCK and (event in ('open','os.listdir','os.scandir','subprocess.Popen','os.system') or event.startswith('socket.')):
        blocked.append(event);raise RuntimeError('prohibited actual access '+event)
sys.addaudithook(hook)
def record(name,good,events=None,error=None):results.append({'name':name,'passed':bool(good),'events':events,'error':error})
def case(mode):
    events=[];files={};printed=[];saved={};instant=datetime.datetime(2026,1,1,tzinfo=datetime.timezone.utc)
    class P(PurePosixPath):
        def resolve(self,strict=True):return P('/fictional/alias') if mode=='outer-parent-alias' and self==P(C/'evidence') else self
        def mkdir(self,**kw):events.append('mkdir');assert kw=={'mode':0o700};files[str(self)]=None
        def exists(self):return str(self) in files
        def read_bytes(self):
            events.append('read-transcript')
            if mode=='transcript-read-failure':raise OSError('fictional transcript read failure')
            return files[str(self)]
    ns={'Path':P,'json':json,'datetime':datetime,'hashlib':hashlib,'base64':base64}
    exec(code,ns)
    guard_ref={'path':ns['GUARD_REVIEW_PATH'],'sha256':'6'*64}
    outer=P(ns['OUT']);selfref={'path':str(ns['SELF']),'sha256':hashlib.sha256(source).hexdigest()}
    peer={'path':'/fictional/peer','sha256':'1'*64};reviewref={'path':'/fictional/root-review','sha256':'2'*64}
    concreteref={'path':'/fictional/concrete','sha256':'3'*64};activationref={'path':str(C/'evidence/mock-activation.json'),'sha256':'4'*64}
    recoveryref={'path':'/fictional/recovery','sha256':'5'*64}
    concrete={'bindings':{'root_source_review':guard_ref,'root_activation':activationref,'root_recovery_certificate':recoveryref},'expected_input_sha256':{ns['RECIPE']['path']:ns['RECIPE']['sha256']},'command_argv':['fictional','unchanged','argv']}
    expected=copy.deepcopy(concrete)
    if mode=='concrete-argv-substitution':concrete['command_argv']=['changed']
    if mode=='concrete-extra-field':concrete['accepted']=True
    if mode=='recipe-pin-substitution':concrete['expected_input_sha256'][ns['RECIPE']['path']]='f'*64
    source_refs=[selfref,ns['RECIPE'],recipe['template_binder'],recipe['guard'],recipe['runner'],guard_ref,peer]
    review={'schema':'hol_remaining100_completed_audit_outer_root_source_review_v2','issuer':'root','recorded_utc':instant.isoformat(),'source_review_passed':True,'blocking_findings':[],'checked_files':{r['path']:r['sha256'] for r in source_refs},'independent_source_review':peer,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
    activation=dict.fromkeys('schema issuer one_shot serial_slot_assigned all_jobs_since_recovery_listed issued_utc recipe guard root_source_review recovery_certificate baseline_activation producer_plan fresh_absence resource_policy report proof_acceptance full_port_complete'.split())
    activation.update(schema='hol_remaining100_completed_audit_root_activation_v3',issuer='root',one_shot=True,serial_slot_assigned=True,all_jobs_since_recovery_listed=True,issued_utc=instant.isoformat(),recipe=ns['RECIPE'],guard=recipe['guard'],root_source_review=guard_ref,recovery_certificate=recoveryref,resource_policy=recipe['resource_policy'],report=recipe['report'],proof_acceptance=False,full_port_complete=False)
    if mode=='future-activation':activation['issued_utc']=(instant+datetime.timedelta(seconds=1)).isoformat()
    if mode=='not-one-shot':activation['one_shot']=False
    if mode=='review-execution-authority':review['execution_authorization']=True
    guardreview={'schema':'hol_remaining100_completed_audit_root_source_review_v3','source_review_passed':True,'blocking_findings':[],'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,'checked_files':{**recipe['pure_helper_pins'],ns['RECIPE']['path']:ns['RECIPE']['sha256'],recipe['guard']['path']:recipe['guard']['sha256']}}
    if mode=='late-review-unbound':review['checked_files'][guard_ref['path']]='7'*64
    if mode=='late-review-helper-omitted':guardreview['checked_files'].pop(next(iter(recipe['pure_helper_pins'])))
    if mode=='late-review-wrong-schema':guardreview['schema']='hol_remaining100_completed_audit_root_source_review_v2'
    if mode=='late-review-acceptance':guardreview['proof_acceptance']=True
    if mode=='late-review-path-substitution':guard_ref['path']='/fictional/other-review'
    data={ns['RECIPE']['path']:recipe,reviewref['path']:review,concreteref['path']:concrete,activationref['path']:activation,guard_ref['path']:guardreview}
    refs={r['path']:r['sha256'] for r in [*source_refs,concreteref,reviewref,activationref]}
    def read(p,h):
        events.append('read:'+str(p));assert refs[str(p)]==h
        if mode=='binder-hash' and str(p)==recipe['template_binder']['path']:raise ValueError('fictional binder changed')
        if str(p)==recipe['template_binder']['path']:return binder_bytes
        if str(p) in data:return json.dumps(data[str(p)]).encode()
        return b'fictional checked source'
    def checked(ref):return ns['strict_json'](read(ref['path'],ref['sha256']))
    class Parser:
        def add_argument(self,*a,**kw):pass
        def parse_args(self):return types.SimpleNamespace(concrete=concreteref['path'],concrete_sha256=concreteref['sha256'],outer_source_review=reviewref['path'],outer_source_review_sha256=reviewref['sha256'])
    def compile_fake(content,filename,kind,**kw):
        events.append('compile-binder');assert content is binder_bytes and filename==recipe['template_binder']['path'] and kw=={'dont_inherit':True,'optimize':0};return content
    def exec_fake(content,namespace):
        events.append('dispatch-binder');assert content is binder_bytes
        namespace['instantiate']=lambda r,b:copy.deepcopy(expected)
    def identity(pid):
        events.append('identity:'+str(pid))
        if mode=='launcher-identity-failure' and pid==301:raise OSError('fictional process read failure')
        if mode=='runner-identity-failure' and pid==302:raise OSError('fictional process read failure')
        return {'pid':pid,'parent_pid':999 if mode=='runner-parent-mismatch' and pid==302 else 301,'process_group':300,'session':300,'start_ticks':pid*10,'raw_proc_stat':'fictional raw identity'}
    def save(name,value):
        events.append('save:'+name)
        if mode=='launch-record-failure' and name=='launch-start.json':raise OSError('fictional launch save failure')
        if mode=='runner-record-failure' and name=='runner-start.json':raise OSError('fictional runner save failure')
        if mode=='outcome-save-failure' and name=='outer-outcome.json':raise OSError('fictional outcome save failure')
        assert name not in saved;saved[name]=copy.deepcopy(value)
    class Stream:
        def __init__(self,path):self.path=str(path)
        def __enter__(self):return self
        def __exit__(self,*a):events.append('close-transcript')
        def flush(self):events.append('flush-transcript')
        def fileno(self):return 91
    def open_fake(path,modearg):
        events.append('open-transcript');assert modearg=='xb' and str(path)==str(outer/'runner-combined-output.bin') and str(path) not in files
        if mode=='transcript-open-failure':raise OSError('fictional transcript open failure')
        files[str(path)]=b'';return Stream(path)
    raw=bytes(range(256))+b'\x00\xff\xfe\nraw transcript\n'
    class Runner:
        pid=302
        def wait(self):events.append('wait');return 7 if mode=='runner-nonzero' else -9 if mode=='runner-signal' else 0
    def popen(argv,**kw):
        events.append('Popen');assert argv==expected['command_argv'] and set(kw)=={'cwd','stdout','stderr'} and kw['stderr']=='fictional STDOUT' and kw['cwd']==P(C.parent.parent)
        if mode=='popen-failure':raise OSError('fictional Popen failure')
        files[kw['stdout'].path]=raw;return Runner()
    clocks=[0]
    def now():
        clocks[0]+=1;events.append('clock')
        return instant+datetime.timedelta(seconds=120.001 if mode=='late-stale-activation' and clocks[0]>=3 else 120 if mode=='exact120' else 0)
    def exists(path):
        return (mode=='outer-exists' and str(path)==str(outer)) or (mode=='audit-exists' and str(path)==recipe['audit_directory']) or (mode=='job-evidence-exists' and str(path)==recipe['job_evidence'])
    ns.update(_OUTER_CHECKED_REF=selfref if mode!='missing-loader-entry' else {},_READ_CHECKED=read,
       checked_json=checked,argparse=types.SimpleNamespace(ArgumentParser=Parser),compile=compile_fake,exec=exec_fake,
       process_identity=identity,save=save,open=open_fake,subprocess=types.SimpleNamespace(Popen=popen,STDOUT='fictional STDOUT'),
       os=types.SimpleNamespace(getpid=lambda:301,path=types.SimpleNamespace(lexists=exists),fsync=lambda fd:events.append('fsync-transcript')),
       now=now,print=lambda value,**kw:printed.append(value+'\n'))
    result=None;error=None
    try:result=ns['main']()
    except BaseException as e:error=type(e).__name__+': '+str(e)
    preflight={'missing-loader-entry','concrete-argv-substitution','concrete-extra-field','recipe-pin-substitution','binder-hash','outer-parent-alias','outer-exists','audit-exists','job-evidence-exists','review-execution-authority'}
    preflight.update({'late-review-unbound','late-review-helper-omitted','late-review-wrong-schema','late-review-acceptance','late-review-path-substitution'})
    partial={'transcript-read-failure','outcome-save-failure'}
    success=mode in {'pass','exact120'}
    good=True
    if mode in preflight:good=error is not None and 'mkdir' not in events and 'Popen' not in events and not saved and not printed
    elif mode in partial:good=error is not None and 'outer-outcome.json' not in saved and not printed and 'launch-start.json' in saved
    else:
        outcome=saved.get('outer-outcome.json');good=error is None and outcome is not None and result==(0 if success else 1)
        if good:
            transcript=outcome['runner_combined_output'];actual=files.get(str(outer/'runner-combined-output.bin'),b'')
            good=printed==[ns['canonical'](outcome)+'\n'] and base64.b64decode(transcript['data'],validate=True)==actual and transcript['byte_count']==len(actual) and transcript['sha256']==hashlib.sha256(actual).hexdigest()
            good=good and all(outcome[k] is False for k in ['direct_tool_terminal_collected','proof_acceptance','full_port_complete']) and outcome['root_terminal_verification'] is None
            if mode in {'late-stale-activation','future-activation','not-one-shot','launcher-identity-failure','launch-record-failure','transcript-open-failure'}:good=good and 'Popen' not in events and outcome['runner_exit_code'] is None
            if 'Popen' in events and mode!='popen-failure':good=good and 'wait' in events and outcome['runner_pid']==302
            if success:good=good and events.index('save:launch-start.json')<events.index('Popen')<events.index('save:runner-start.json')<events.index('wait')<events.index('save:outer-outcome.json')
    record('mocked wrapper '+mode,good,events,error)
for mode in ['late-review-unbound','late-review-helper-omitted','late-review-wrong-schema','late-review-acceptance','late-review-path-substitution','pass','exact120','missing-loader-entry','concrete-argv-substitution','concrete-extra-field','recipe-pin-substitution','binder-hash','outer-parent-alias','outer-exists','audit-exists','job-evidence-exists','review-execution-authority','late-stale-activation','future-activation','not-one-shot','launcher-identity-failure','launch-record-failure','transcript-open-failure','popen-failure','runner-identity-failure','runner-parent-mismatch','runner-record-failure','runner-nonzero','runner-signal','transcript-read-failure','outcome-save-failure']:case(mode)

for mode in ['pass','python-hash','target-hash','interpreter','isolated','ignore_environment','no_user_site','optimize','bytecode','LD_PRELOAD','DYLD_FOO','OCAMLPARAM','PYTHONPATH']:
    events=[];fs=types.SimpleNamespace(flags=types.SimpleNamespace(isolated=1,ignore_environment=1,no_user_site=1,optimize=0),dont_write_bytecode=mode!='bytecode',executable=recipe['python']['path'] if mode!='interpreter' else '/fictional/python')
    if mode in ['isolated','ignore_environment','no_user_site']:setattr(fs.flags,mode,0)
    if mode=='optimize':fs.flags.optimize=1
    class P(PurePosixPath):
        def resolve(self,strict=True):return self
    def read(p,h):
        events.append('read:'+str(p))
        if mode=='python-hash' and str(p)==recipe['python']['path'] or mode=='target-hash' and str(p)==str(A/'launcher.py'):raise ValueError('fictional hash mismatch')
        return source if str(p)==str(A/'launcher.py') else b'fictional interpreter'
    def compile_fake(b,p,kind,**kw):assert b is source and kw=={'dont_inherit':True,'optimize':0};return b
    def dispatch(b,ns):
        assert b is source and ns['_READ_CHECKED'] is read and ns['_OUTER_CHECKED_REF']=={'path':str(A/'launcher.py'),'sha256':hashlib.sha256(source).hexdigest()};events.append('dispatch')
    def require(v,m):
        if not v:raise ValueError(m)
    variables={mode:'fictional'} if mode in ['LD_PRELOAD','DYLD_FOO','OCAMLPARAM','PYTHONPATH'] else {}
    ns={'Path':P,'sys':fs,'os':types.SimpleNamespace(environ=variables),'regular_bytes':read,'require':require,'compile':compile_fake,'exec':dispatch}
    error=None
    try:exec(loadercode,ns)
    except Exception as e:error=type(e).__name__+': '+str(e)
    record('mocked loader '+mode,(error is None and events[-1]=='dispatch') if mode=='pass' else error is not None and 'dispatch' not in events,events,error)
def regular(t):return next(n for n in ast.parse(t).body if isinstance(n,ast.FunctionDef) and n.name=='regular_bytes')
record('outer loader regular reader AST equals reviewed guard',ast.dump(regular(loader))==ast.dump(regular(guard_source)))
BLOCK=False
report={'schema':'hol_remaining100_outer_independent_pure_tests_v2','cases':len(results),'passed':sum(r['passed'] for r in results),'results':results,'forbidden_operation_attempts':blocked,'all_runtime_apis_and_outputs_fictional':True,'actual_wrapper_loader_runner_guard_or_auditor_executed':False,'proof_acceptance':False,'full_port_complete':False}
(O/'independent-outer-result.json').open('x').write(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({k:report[k] for k in ['cases','passed','forbidden_operation_attempts']}))
if report['passed']!=report['cases'] or blocked:raise SystemExit(1)
