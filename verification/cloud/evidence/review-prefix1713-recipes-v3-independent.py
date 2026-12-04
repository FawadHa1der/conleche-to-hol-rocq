#!/usr/bin/env python3
"""Repository-only review and blocked pure replay of fresh prefix1713 recipes."""
import ast
import builtins
import copy
from contextlib import ExitStack
import datetime
import hashlib
import io
import json
import math
import os
from pathlib import Path
import re
import subprocess
from types import SimpleNamespace
from unittest.mock import patch

R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud'
AUTHOR=C/'evidence/failed-main-prefix1713-launch-source-v3'
OUT=C/'evidence/failed-main-prefix1713-launch-independent-v3'
checked={}
def read(path,digest=None):
    path=Path(path)
    assert path.is_absolute() and path.is_relative_to(R) and '..' not in path.parts
    assert path.suffix in {'.json','.jsonl','.py','.md','.txt','.log','.diff','.v'},str(path)
    data=path.read_bytes();h=hashlib.sha256(data).hexdigest()
    assert digest is None or h==digest,str(path)
    assert str(path)not in checked or checked[str(path)]==h,str(path)
    checked[str(path)]=h;return data
def J(path,digest=None):return json.loads(read(path,digest))
PP=C/'failed-main-prefix1713-preparation-launch-candidate-v3.json'
XP=C/'failed-main-prefix1713-execute-launch-candidate-v3.json'
p=J(PP,'fc0a88924b5a3b0a0df8e4e660df63f45067ce9cd252982b87a80183b8a514a0')
x=J(XP,'27c47fdf6823381c19b3b641dfcd8281b21f274e4866469c5ef7da0c00a050f1')
freeze=J(AUTHOR/'source-freeze.json','188da093140e99ce2b9a77e4990ef6a6b98eaa89ce002f38641e90024e041b7e')
manifest=J(AUTHOR/'manifest.json','c6b0fc962e4e9fce69e8f6f1bbb140a0bd6cc0138ac387dde524ba1273803e54')
for path,row in manifest['files'].items():
    read(path,row if isinstance(row,str) else row['sha256'])
for path,digest in freeze['repository_inputs_checked'].items():read(path,digest)
oldp=J(C/'failed-main-prefix1713-preparation-launch-candidate-v2.json','09637735e469535121e814f809dd8d5b1537af2b1936e7b3e306d37d0bd49908')
oldx=J(C/'failed-main-prefix1713-execute-launch-candidate-v2.json','2faa588b160086eb5036b2a87171c233233dd8594e0eccd320b5ad7d303d23cd')
for q in (p,x):
    for name,digest in q['source_pins'].items():read(C/name,digest)
    for key in ('origin_spec','root_source_clearance','independent_source_clearance','guard_program'):
        read(q[key]['path'],q[key]['sha256'])
    assert q['root_source_clearance']['sha256']=='50d09bf6918831c63666962732fe460823112d29e4b81e9a14f8b7ec3530c1fa'
    assert q['independent_source_clearance']['sha256']=='91de9821f2d9821eacd0d6ccadc0e07f9661709ef1d9c42a60fa083deb462c85'
    assert q['origin_spec']==oldp['origin_spec']
    assert q['source_pins']['rocq_failed_main_prefix_v4.py']=='376c8d0a735f6815c970611c8229c7d079b71dad87c886d8de5cd5815c4275c6'
    assert q['source_pins']['rocq_failed_main_prefix_common_v4.py']=='e29444b642f49d15ecfc71e6d59ec28da6a77dad09b7bffb362c5f870d8d0b71'
    assert q['completed_auditor']['sha256']=='0cca100b6a3024c0d3a690ed29bef17153d831fa39f036208052cf578186cea2'
external={};repo_inputs={}
for path,digest in p['expected_input_sha256_except_self'].items():
    pp=Path(path)
    if not pp.is_relative_to(R) or pp.suffix=='.gz':external[path]=digest
    else:read(pp,digest);repo_inputs[path]=digest
assert len(external)==5 and len(repo_inputs)==68
assert all(oldp['expected_input_sha256_except_self'].get(path)==digest for path,digest in external.items())
assert external==freeze['unchanged_original_external_or_archive_descriptors_not_read']
assert p['runner_input_paths']==sorted([*p['expected_input_sha256_except_self'],str(PP)])
assert len(p['runner_input_paths'])==len(set(p['runner_input_paths']))==74
assert len(p['command_argv'])==198 and len(p['runner_expected_output_paths'])==8
assert p['outer_policy']==oldp['outer_policy']
assert p['outer_policy']['rss_cap_bytes']==2*2**30 and p['outer_policy']['reserve_bytes']==7*2**30 and p['outer_policy']['timeout_seconds']==1800
assert x['dependency_policy']==oldx['dependency_policy'] and x['kernel_policy']==oldx['kernel_policy']
assert x['dependency_policy']=={'rss_cap_bytes':2**30,'reserve_bytes':7*2**30,'timeout_seconds':120.0}
assert x['kernel_policy']=={'rss_cap_bytes':16*2**30,'reserve_bytes':7*2**30,'timeout_seconds':3600.0}
assert x['maximum_measured_admission_requirement_bytes']==23*2**30
assert p['output_coverage']==oldp['output_coverage']
assert x['outer_lock']is None and x['outer_shared_runner']is None
assert x['command_argv']is None and x['new_request_sha256']is None and x['new_preflight_sha256']is None and x['actual_runtime_environment_manifest_sha256']is None
spec=J(p['origin_spec']['path'],p['origin_spec']['sha256'])
assert spec['schema']=='rocq_failed_main_prefix_origin_v2'
assert len(spec['boundary']['completed'])==1713 and len(spec['boundary']['reused'])==269
assert len(set(spec['boundary']['completed'])-set(spec['boundary']['reused']))==1444
assert set(spec['boundary']['completed']).isdisjoint(spec['boundary']['suffix'])
assert spec['boundary']['frontier']==x['whole_recursive_kernel_targets']==['SourceParallelWorkerStopAvailability']
assert spec['boundary']['failed']==spec['boundary']['suffix'][0] and len(spec['boundary']['suffix'])==9
assert spec['bindings']==J(oldp['origin_spec']['path'])['bindings']
for key in ('archive','identity','request','result'):
    ref=spec['bindings'][key];assert external[ref['path']]==ref['sha256']
assert spec['boundary']['completed'][-1]=='SourceParallelWorkerStopAvailability'
for key in ('root_source_clearance','independent_source_clearance'):
    report=J(p[key]['path'],p[key]['sha256'])
    assert report['full_port_complete']is False and report['proof_acceptance']is False and report['usable_as_origin']is False
guard=read(p['guard_program']['path'],p['guard_program']['sha256']).decode()
tree=ast.parse(guard)
allowed=ast.literal_eval(next(n.value for n in tree.body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='allowed'))
assert allowed=={str(C/'linux_job.py'):p['outer_runner']['sha256'],str(C/'rocq_failed_main_prefix_v4.py'):p['source_pins']['rocq_failed_main_prefix_v4.py'],str(C/'review_rocq_failed_main_prefix_v4.py'):p['completed_auditor']['sha256']}
for path,digest in allowed.items():read(path,digest)
for row in p['scheduling_predecessor']['controls'].values():read(row['path'],row['sha256'])
assert x['scheduling_predecessor']==p['scheduling_predecessor']
assert p['scheduling_predecessor']['session_id']==2664
assert not p['scheduling_predecessor']['historical_boundary_is_current_authorization']
for q in (p,x):
    gate=q['root_scheduling_gate']
    assert gate['gate_path']is None and gate['gate_sha256']is None
    assert gate['required'] and gate['issuer']=='root' and gate['one_shot_serial_slot_required']
    assert gate['canonical_gate_must_equal_lexical_path_inside_repository_evidence']
    assert gate['all_intervening_jobs_and_command_receipts_must_be_listed']
    assert gate['fresh_raw_absence_must_cover124_baseline_and_all_later_recorded_groups']
    assert gate['future_HOL_V6_session']is None and not gate['future_HOL_V6_terminal_known']
    assert not gate['actual_root_wrapper_or_gate_created']

# Independently reconstruct the literal vectors rather than trusting rendered diff.
python=p['python']['path'];producer=str(C/'rocq_failed_main_prefix_v4.py');runner=str(C/'linux_job.py')
prep=[python,'-I','-B','-c',guard,producer,allowed[producer],'prepare','--origin-spec',p['origin_spec']['path'],'--origin-spec-sha256',p['origin_spec']['sha256'],'--build',p['build']]
argv=[python,'-I','-B','-c',guard,runner,allowed[runner],'--cwd',str(R),'--evidence',p['outer_evidence'],'--timeout','1800','--rss-gib','2','--reserve-gib','7','--lock',p['shared_lock']]
argv += [v for path in p['runner_input_paths'] for v in ['--input',path]]
argv += [v for path in p['runner_expected_output_paths'] for v in ['--output',path]]
argv += ['--',*prep]
assert prep==p['producer_command_argv'] and argv==p['command_argv']
assert p['runner_expected_output_paths']==[p['build']+'/'+n for n in p['output_coverage']['outer_runner_hashes_exact_bounded_controls']]
assert p['build']==x['build']=='/workspace/.proof-native/worker-count-decision-prefix1713-v3'
assert p['build']not in [oldp['build'],spec['prefix'],str(Path(spec['bindings']['result']['path']).parent)]

# Rerun the inspected author harness with one exclusive output-path substitution.
# Its fake guard and retained-row tests remain unchanged; all real dispatch,
# process/lock calls and nonrepository file accesses are blocked around replay.
source=AUTHOR/'test-recipes-v3.py';code=read(source).decode()
needle="with (E/'pure-tests-v3.json').open('x')as out:"
assert code.count(needle)==1
replay_path=OUT/'author-pure-replay.py';output_path=OUT/'author-pure-replay.json'
replay_code=code.replace(needle,"with Path("+repr(str(output_path))+").open('x')as out:")
OUT.mkdir(exist_ok=False)
with replay_path.open('x')as stream:stream.write(replay_code)
previous_open=builtins.open;previous_io=io.open;previous_osopen=os.open
def guard_path(file,mode='r'):
    if isinstance(file,(str,bytes,os.PathLike)):
        path=Path(os.fsdecode(file));path=path if path.is_absolute() else R/path
        assert path.is_relative_to(R) and path.suffix in {'.py','.json','.jsonl','.md','.txt','.log','.diff','.v'},str(path)
        if any(v in str(mode) for v in ('w','a','x','+')):assert path==output_path and mode=='x'
def opened(original):
    def guarded(file,mode='r',*args,**kwargs):guard_path(file,mode);return original(file,mode,*args,**kwargs)
    return guarded
def fdopen(path,flags,*args,**kwargs):
    guard_path(path)
    assert not flags & (os.O_WRONLY|os.O_RDWR|os.O_CREAT|os.O_TRUNC|os.O_APPEND)
    return previous_osopen(path,flags,*args,**kwargs)
ns={'__file__':str(replay_path),'__name__':'independent_pure_recipe_replay'}
with ExitStack() as stack:
    stack.enter_context(patch('builtins.open',side_effect=opened(previous_open)))
    stack.enter_context(patch('io.open',side_effect=opened(previous_io)))
    stack.enter_context(patch('os.open',side_effect=fdopen))
    for target in ['subprocess.Popen','subprocess.run','subprocess.call','subprocess.check_call','subprocess.check_output','os.system','os.fork','os.posix_spawn','os.posix_spawnp','fcntl.flock','runpy.run_path']:
        stack.enter_context(patch(target,side_effect=AssertionError('actual execution/lock forbidden')))
    exec(compile(replay_code,str(replay_path),'exec'),ns)
replayed=J(output_path)
author_tests=J(AUTHOR/'pure-tests-v3.json',freeze['pure_tests']['sha256'])
assert replayed['positive']==5 and replayed['negative']==126
assert replayed['cases']==author_tests['cases']
assert {k:v for k,v in replayed.items() if k!='harness_sha256'}=={k:v for k,v in author_tests.items() if k!='harness_sha256'}
read(replay_path,replayed['harness_sha256'])

# Additional independent fake-guard probes for boundaries omitted from author cases.
guard_nodes=[n for n in tree.body if not isinstance(n,(ast.Import,ast.ImportFrom))]
def additional(kind):
    selected=producer;calls=[]
    fake_sys=SimpleNamespace(flags=SimpleNamespace(isolated=1,ignore_environment=1,no_user_site=1,optimize=0),dont_write_bytecode=kind!='bytecode_enabled',executable=python,argv=['guard',selected,allowed[selected],'execute'],path=[])
    if kind=='short_argv':fake_sys.argv=['guard',selected]
    if kind=='lexical_alias':fake_sys.argv[1]=str(C)+'/./rocq_failed_main_prefix_v4.py'
    class FakePath:
        def __init__(self,value):self.value=str(value)
        def resolve(self,strict=True):return FakePath('/different-python' if kind=='python_alias' and self.value==python else self.value)
        def read_bytes(self):return self.value.encode()
        @property
        def parent(self):return FakePath(str(Path(self.value).parent))
        def __str__(self):return self.value
        def __eq__(self,other):return isinstance(other,FakePath) and self.value==other.value
    class FakeHash:
        def __init__(self,data):self.path=data.decode()
        def hexdigest(self):
            if self.path==python:return p['python']['sha256']
            return '0'*64 if kind=='source_bytes' and self.path==selected else allowed.get(self.path,'bad')
    local={'sys':fake_sys,'os':SimpleNamespace(environ={}), 'hashlib':SimpleNamespace(sha256=FakeHash),'Path':FakePath,'runpy':SimpleNamespace(run_path=lambda *args,**kwargs:calls.append((args,kwargs)))}
    try:exec(compile(ast.Module(body=guard_nodes,type_ignores=[]),'<independent-fake-guard>','exec'),local)
    except RuntimeError:assert calls==[];return
    raise AssertionError('guard accepted '+kind)
extra=['bytecode_enabled','short_argv','lexical_alias','python_alias','source_bytes']
for case in extra:additional(case)
read(Path(__file__))
for path,digest in list(checked.items()):read(path,digest)
record={'schema':'prefix1713_v3_independent_recipe_audit_v1','status':'source_only_recipe_review_passed_pending_root_gate_and_wrapper',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'blocking_findings':[],
    'checked_file_count':len(checked),'literal_preparation_argv_elements':198,'runner_inputs':74,'bounded_runner_outputs':8,
    'repository_runner_inputs_hashed':68,'external_or_archive_descriptors_unchanged_not_read':external,
    'original_prefix_modules':1713,'historical_fresh_compiles':1444,'historical_partial_reuse':269,'failed_suffix_excluded':9,
    'fresh_build':p['build'],'source_schema_v4_origin_schema_v2':True,'source_root_clearance_bound':True,
    'preparation_policy_unchanged':True,'dependency_and_kernel_policies_unchanged':True,'kernel_max_admission_bytes':23*2**30,
    'execute_and_auditor_actual_anchors_still_null':True,'execute_outer_lock_absent':True,
    'runtime_guard_literal_bytes_bound':True,'author_pure_cases_replayed':{'positive':5,'negative':126},'additional_fake_guard_refusals':extra,
    'historical_scheduling_boundary':{'session_id':2664,'collected_exit_code':0,'groups':124,'strict_raw_rows':189},
    'root_canonical_one_shot_gate_and_all_later_jobs_required':True,'HOL_V6_runtime_status_assumed':False,
    'actual_interpreter_prefix_build_objects_archives_process_resources_or_lock_read':False,
    'actual_outer_gate_or_wrapper_created':False,'actual_jobs_launched':0,'execution_authorization':False,
    'launchable':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
for name,value in [('checked-inputs.json',checked),('audit.json',record)]:
    with (OUT/name).open('x')as stream:json.dump(value,stream,sort_keys=True,indent=2);stream.write('\n')
print(json.dumps({'status':record['status'],'checked_files':len(checked),'author_cases_replayed':131,'additional_cases':len(extra),
    'audit_sha256':hashlib.sha256((OUT/'audit.json').read_bytes()).hexdigest()},sort_keys=True))
