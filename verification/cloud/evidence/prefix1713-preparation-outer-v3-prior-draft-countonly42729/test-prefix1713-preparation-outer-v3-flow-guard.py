#!/usr/bin/env python3
"""AST-only mocked outer flow and external exact-buffer guard probes."""
import argparse
import ast
import datetime
import hashlib
import io
import json
from pathlib import Path
import re
import stat
from types import SimpleNamespace
import traceback

C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
SOURCE=C/'evidence/launch-prefix1713-preparation-actual-v3.py'
GUARD=C/'evidence/run-prefix1713-preparation-guard-v3.py'
OUT=C/'evidence/prefix1713-preparation-outer-v3-flow-guard-confirmed42729-tests'
plan=json.loads((C/'failed-main-prefix1713-preparation-launch-candidate-v3.json').read_bytes())
tree=ast.parse(SOURCE.read_text());defs=[n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))]
constants=[n for n in tree.body if isinstance(n,ast.Assign)]
base={'__file__':str(SOURCE),'Path':Path,'re':re,'json':json,'datetime':datetime,'hashlib':hashlib,
      'traceback':traceback,'stat':stat,'math':__import__('math')}
exec(compile(ast.Module(body=constants+defs,type_ignores=[]),'<outer-definitions-only>','exec'),base)
cases=[]
def good(label,fn):fn();cases.append({'case':label,'accepted':True})
def bad(label,fn):
    try:fn()
    except (ValueError,KeyError,TypeError,RuntimeError,AssertionError):cases.append({'case':label,'rejected':True});return
    raise AssertionError('negative accepted: '+label)

def main_flow(kind):
    ns=dict(base);events=[];saved={};calls=[];printed=[]
    class FakeFile(io.StringIO):
        def fileno(self):return 999999
        def __exit__(self,*args):return False
    stream=FakeFile()
    class FakePath:
        def __init__(self,value):self.value=str(value)
        def __str__(self):return self.value
        def mkdir(self,**kwargs):
            events.append('mkdir')
            if kind=='existing_outer':raise FileExistsError('synthetic prior outer attempt')
        def open(self,mode):
            assert self.value==plan['outer_log'] and mode=='x'
            events.append('exclusive-log')
            if kind=='existing_log':raise FileExistsError('synthetic prior log')
            return stream
    class Snapshot:
        def finish(self):events.append('initial-finish');return {}
    class Parser:
        def __init__(self,*args,**kwargs):pass
        def add_argument(self,*args,**kwargs):pass
        def parse_args(self):return SimpleNamespace(root_scheduling_gate='SYNTHETIC-ROOT-GATE',root_scheduling_gate_sha256='a'*64)
    ns.update(Snapshot=Snapshot, argparse=SimpleNamespace(ArgumentParser=Parser),
        runtime_guard=lambda:events.append('guard'),load_runtime_helpers=lambda:events.append('helpers'),
        os=SimpleNamespace(getpid=lambda:700000,fsync=lambda fd:events.append('fsync')),
        __doc__='synthetic main flow only',print=lambda value,**kw:printed.append(value))
    for name in ('BUILD','EVIDENCE','LOG','OUT'):ns[name]=FakePath(base[name])
    def canonical(path,snapshot):
        events.append('canonical')
        if kind=='aliased_parent':raise ValueError('synthetic alias')
    ns['canonical_fresh_parent']=canonical
    ns['fresh']=lambda paths:events.append('fresh')
    ns['save']=lambda name,value:(saved.setdefault(name,value),events.append('save-'+name))
    def preflight(*args):
        events.append('preflight')
        if kind=='preflight_refusal':raise ValueError('synthetic failed pin')
        if kind=='scan_refusal':raise ns['GroupScanRefusal']({'synthetic_rejected_scan':True})
        return plan,{'PYTHONDONTWRITEBYTECODE':'1'},{'synthetic_preflight':True}
    ns['preflight']=preflight
    def call(argv,**kwargs):
        assert argv==plan['command_argv'] and len(argv)==198
        assert kwargs['cwd']==base['ROOT'] and kwargs['stdout']is stream and kwargs['env']=={'PYTHONDONTWRITEBYTECODE':'1'}
        calls.append(argv);events.append('child')
        if kind=='spawn_refusal':raise OSError('synthetic spawn refused')
        return 0 if kind=='success'else -9 if kind=='signaled_child'else 1
    ns['subprocess']=SimpleNamespace(call=call,STDOUT='SYNTHETIC-STDERR')
    main=next(n for n in defs if isinstance(n,ast.FunctionDef)and n.name=='main')
    exec(compile(ast.Module(body=[main],type_ignores=[]),'<mocked-main>','exec'),ns)
    try:ns['main']()
    except SystemExit as exit:
        assert kind not in ('aliased_parent','existing_outer')
        outcome=saved['outer-outcome.json'];assert exit.code==outcome['outer_exit_code']
        assert len(printed)==1 and json.loads(printed[0])==outcome
        assert outcome['proof_acceptance']is False and outcome['full_port_complete']is False and outcome['usable_as_origin']is False
        assert outcome['kernel_executed']is False and outcome['complete_independent_preparation_audit_required_before_execute']is True
        if kind=='success':
            assert exit.code==0 and outcome['status']=='preparation_exited_zero_full_audit_still_required'
            assert 'launch-failure.json'not in saved
        else:assert exit.code==1
        if kind in ('preflight_refusal','scan_refusal','existing_log'):
            assert calls==[] and outcome['preparation_runner_exit_code']is None
        else:assert len(calls)==1
        if kind=='scan_refusal':assert saved['launch-failure.json']['prior_group_scan']=={'synthetic_rejected_scan':True}
        if kind=='signaled_child':assert outcome['preparation_runner_exit_code']==-9
    except (ValueError,FileExistsError):
        assert kind in ('aliased_parent','existing_outer') and calls==[] and saved=={}
    else:raise AssertionError('main did not exit')
    if calls:assert events.index('save-preflight.json')<events.index('exclusive-log')<events.index('child')
for kind in ['success','failed_child','preflight_refusal','scan_refusal','aliased_parent','existing_outer','existing_log','spawn_refusal','signaled_child']:
    good('mocked-main-'+kind,lambda kind=kind:main_flow(kind))

guard_source=GUARD.read_text();guard_tree=ast.parse(guard_source)
guard_nodes=[n for n in guard_tree.body if not isinstance(n,(ast.Import,ast.ImportFrom))]
LAUNCHER_SHA=hashlib.sha256(SOURCE.read_bytes()).hexdigest()
PYTHON=plan['python']['path'];GATE=str(C/'evidence/SYNTHETIC-DO-NOT-LAUNCH-gate.json')
hashes={PYTHON:plan['python']['sha256'],str(SOURCE):LAUNCHER_SHA,
    str(C/'hol_remaining100_snapshot_v2.py'):'33f8e49a9fa0b7e3e96d9e05004236a213bf418c6bcf3a8879bc64ec384a35aa',
    str(C/'linux_job.py'):plan['outer_runner']['sha256'],str(base['PLAN']):base['PLAN_SHA'],
    str(base['ROOT_RECIPE_REVIEW']):base['ROOT_RECIPE_REVIEW_SHA'],GATE:'a'*64}
def guard_case(kind=None,override=None):
    calls=[];compiled=[];reads=[];stats={}
    flags=SimpleNamespace(isolated=1,ignore_environment=1,no_user_site=1,optimize=0)
    if kind in ('isolated','ignore_environment','no_user_site'):setattr(flags,kind,0)
    if kind=='optimized':flags.optimize=1
    argv=['fake-guard',GATE,'a'*64]
    if kind=='short_argv':argv=argv[:-1]
    if kind=='extra_argv':argv+=['extra']
    if kind=='relative_gate':argv[1]='relative'
    if kind=='outside_gate':argv[1]='/tmp/not-used.json'
    if kind=='gate_parent_walk':argv[1]=str(C/'evidence')+'/x/../gate.json'
    if kind=='gate_lexical_alias':argv[1]=str(C/'evidence')+'//gate.json'
    if kind=='bad_gate_digest':argv[2]='bad'
    fake_sys=SimpleNamespace(flags=flags,dont_write_bytecode=kind!='bytecode_enabled',executable=PYTHON,argv=argv)
    class FakePath:
        def __init__(self,value):self.value=str(value);self.real=Path(str(value))
        def __str__(self):return self.value
        def __eq__(self,other):return str(self)==str(other)
        def __hash__(self):return hash(self.value)
        def __truediv__(self,value):return FakePath(self.real/value)
        def is_absolute(self):return self.real.is_absolute()
        def is_relative_to(self,parent):return self.real.is_relative_to(Path(str(parent)))
        @property
        def parts(self):return self.real.parts
        def resolve(self,strict=True):
            alias=(kind=='python_alias'and self.value==PYTHON)or(kind=='launcher_alias'and self.value==str(SOURCE))or(kind=='gate_alias'and self.value==GATE)
            return FakePath('/alias')if alias else self
        def read_bytes(self):reads.append(self.value);return ('SYNTHETIC BUFFER '+self.value).encode()
        def lstat(self):
            stats[self.value]=stats.get(self.value,0)+1
            return SimpleNamespace(st_dev=1,st_ino=2 if kind=='identity_changed'and self.value==str(SOURCE)and stats[self.value]>1 else 1,
                st_mode=stat.S_IFIFO if kind=='special_launcher'and self.value==str(SOURCE)else stat.S_IFREG|0o600,
                st_nlink=2 if kind=='hardlinked_launcher'and self.value==str(SOURCE)else 1,
                st_size=10,st_mtime_ns=1,st_ctime_ns=1)
    class FakeHash:
        def __init__(self,data):self.path=data.decode().removeprefix('SYNTHETIC BUFFER ')
        def hexdigest(self):
            corrupt={'python_bytes':PYTHON,'launcher_bytes':str(SOURCE),'snapshot_bytes':str(C/'hol_remaining100_snapshot_v2.py'),
                     'runner_bytes':str(C/'linux_job.py'),'recipe_bytes':str(base['PLAN']),'review_bytes':str(base['ROOT_RECIPE_REVIEW']),'gate_bytes':GATE}
            return '0'*64 if corrupt.get(kind)==self.path else hashes[self.path]
    def compile_fake(buffer,filename,mode,**kwargs):
        assert buffer==('SYNTHETIC BUFFER '+str(SOURCE)).encode()
        assert filename==str(SOURCE)and mode=='exec'and kwargs=={'dont_inherit':True,'optimize':0}
        compiled.append(buffer);return ('EXACT_CHECKED_BUFFER',buffer)
    def exec_fake(code,scope):
        assert code==('EXACT_CHECKED_BUFFER',compiled[-1])
        assert scope['__name__']=='__main__'and scope['__file__']==str(SOURCE)
        assert scope['_EXACT_BUFFER_GUARD']['launcher']=={'path':str(SOURCE),'sha256':LAUNCHER_SHA}
        assert set(scope['_EXACT_BUFFER_GUARD']['helper_sha256'])=={str(C/'linux_job.py'),str(C/'hol_remaining100_snapshot_v2.py')}
        calls.append(scope)
    local={'sys':fake_sys,'os':SimpleNamespace(environ={}if override is None else{override:'active'}),'hashlib':SimpleNamespace(sha256=FakeHash),
           'Path':FakePath,'re':re,'stat':stat,'json':json,'compile':compile_fake,'exec':exec_fake}
    try:exec(compile(ast.Module(body=guard_nodes,type_ignores=[]),'<fake-external-guard>','exec'),local)
    except (RuntimeError,KeyError):
        assert calls==[] and compiled==[]
        raise
    assert kind is None and override is None and len(calls)==len(compiled)==1
    assert set(reads)==set(hashes)
    assert fake_sys.argv==[str(SOURCE),'--root-scheduling-gate',GATE,'--root-scheduling-gate-sha256','a'*64]
good('external-guard-exact-buffer-only',guard_case)
for kind in ['isolated','ignore_environment','no_user_site','optimized','bytecode_enabled','short_argv','extra_argv',
    'relative_gate','outside_gate','gate_parent_walk','gate_lexical_alias','bad_gate_digest','python_alias','launcher_alias','gate_alias',
    'identity_changed','special_launcher','hardlinked_launcher','python_bytes','launcher_bytes','snapshot_bytes','runner_bytes','recipe_bytes','review_bytes','gate_bytes']:
    bad('external-guard-'+kind,lambda kind=kind:guard_case(kind))
for name in ['PYTHONPATH','PYTHONHOME','PYTHONSTARTUP','PYTHONOPTIMIZE','COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM','GLIBC_TUNABLES','LD_PRELOAD','DYLD_INSERT_LIBRARIES']:
    bad('external-guard-override-'+name,lambda name=name:guard_case(override=name))

assert not OUT.exists();OUT.mkdir()
record={'schema':'prefix1713_preparation_outer_v3_mocked_flow_guard_tests_v1','cases':cases,
    'positive':sum(row.get('accepted',False)for row in cases),'negative':sum(row.get('rejected',False)for row in cases),
    'launcher_sha256':LAUNCHER_SHA,'guard_sha256':hashlib.sha256(GUARD.read_bytes()).hexdigest(),
    'harness_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'actual_launcher_or_guard_executed':False,
    'actual_prefix_build_archive_process_resource_lock_or_interpreter_reads':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
with(OUT/'result.json').open('x')as stream:json.dump(record,stream,sort_keys=True,indent=2);stream.write('\n')
print(json.dumps({k:record[k]for k in ['positive','negative','launcher_sha256','guard_sha256']}))
