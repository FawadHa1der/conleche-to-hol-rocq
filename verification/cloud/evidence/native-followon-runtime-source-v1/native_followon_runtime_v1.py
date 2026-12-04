#!/usr/bin/env python3
"""Shared fail-closed contracts for one future native raw-outcome job.

No function here acquires a lock or launches a process. A reviewed external
job-plan hash is a trust anchor, not a proof of the generated artifact's meaning.
"""
import sys
sys.dont_write_bytecode = True
import hashlib
import importlib.util
import os
from pathlib import Path
import re
import stat
import types

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT/'verification/cloud'
PROOF = Path('/workspace/.proof-native')
LOCK = Path('/workspace/.proof-linux/proof.lock')
PROTOCOL_SHA = 'f6ae07ce209123cdcf7daf26965cd8810f33b6d4694a730616f7d65e9b20f73c'
RUNNER_SHA = 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'
GIB = 1024**3

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream,'sha256').hexdigest()

def load_pinned(name,path,digest):
    raw=Path(path).read_bytes()
    require(hashlib.sha256(raw).hexdigest()==digest,'pinned Python helper changed')
    module=types.ModuleType(name);module.__file__=str(path)
    exec(compile(raw,str(path),'exec'),module.__dict__)
    require(sha(path)==digest,'helper changed while loading')
    return module

protocol=load_pinned('native_followon_frozen_pure_protocol',CLOUD/'native_followon_protocol_v1.py',PROTOCOL_SHA)

def absolute(value):
    require(type(value) is str and '\x00' not in value and '\\' not in value,'invalid absolute path')
    path=Path(value)
    require(path.is_absolute() and str(path)==value and '..' not in path.parts and '.' not in path.parts,'noncanonical absolute path')
    return path

def safe(path):
    path=absolute(str(path))
    for part in [*reversed(path.parents),path]:
        require(not part.is_symlink(),'symlinked path: '+str(part))
    return path

def verified_file(path,digest):
    protocol.digest(digest)
    path=safe(path)
    before=path.stat()
    require(stat.S_ISREG(before.st_mode),'nonregular input')
    require(sha(path)==digest,'input hash differs: '+str(path))
    after=path.stat()
    fields=lambda st:(st.st_dev,st.st_ino,st.st_mode,st.st_size,st.st_mtime_ns,st.st_ctime_ns)
    require(fields(before)==fields(after),'input changed while hashing')
    return path

def read_verified(path,digest):
    protocol.digest(digest)
    path=safe(path);before=path.stat()
    require(stat.S_ISREG(before.st_mode),'nonregular metadata input')
    raw=path.read_bytes();after=path.stat()
    fields=lambda st:(st.st_dev,st.st_ino,st.st_mode,st.st_size,st.st_mtime_ns,st.st_ctime_ns)
    require(fields(before)==fields(after) and hashlib.sha256(raw).hexdigest()==digest,'metadata snapshot hash/stat mismatch')
    return raw

def reject_overrides(environment):
    exact={'MAKEFLAGS','MAKEFILES','MFLAGS','GNUMAKEFLAGS','CFLAGS','CPPFLAGS','LDFLAGS','ASFLAGS',
           'CPATH','C_INCLUDE_PATH','CPLUS_INCLUDE_PATH','OBJC_INCLUDE_PATH','COMPILER_PATH','LIBRARY_PATH',
           'GCC_EXEC_PREFIX','CCC_OVERRIDE_OPTIONS','CC','CXX','AR','RANLIB','CON_LECHE_TESTS','CA_PINS','CON_RON',
           'OUT_DIR','PYTHONPATH','PYTHONHOME','BASH_ENV','ENV','CLANG_CONFIG_FILE_SYSTEM_DIR',
           'CLANG_CONFIG_FILE_USER_DIR','CLANG_NO_DEFAULT_CONFIG'}
    prefixes=('LD_','LEAN_','LAKE_','ELAN_','LEAN4EXPORT_','PINDUMP_','GIT_CONFIG')
    for name,value in environment.items():
        require(not value or (name not in exact and not name.startswith(prefixes)),'ambient override: '+name)

def child_environment(output):
    return {'PATH':'/usr/bin:/bin','HOME':str(output/'home'),'TMPDIR':str(output/'tmp'),
            'XDG_CACHE_HOME':str(output/'cache'),'XDG_CONFIG_HOME':str(output/'config'),
            'LANG':'C.UTF-8','LC_ALL':'C.UTF-8','LEAN_NUM_THREADS':'1','CLANG_NO_DEFAULT_CONFIG':'1'}

def expected_child(plan):
    binary,fixture=plan['binary']['path'],plan['fixture']['path']
    argv=[binary,fixture]
    if plan['role']=='reference':
        if plan['entry']=='check_np':argv.append('--no-prelude')
        argv.append('--pins=3')
    return argv

def profile(plan,catalogue):
    _,logical,expected=protocol.validate_catalogue(catalogue)
    fid=plan['fixture_id']
    require(fid in logical,'unrecognized fixture ID')
    if plan['lane']=='expected':
        require(plan['entry']=='checker' and plan['role']=='native' and fid in expected,'invalid expected fixture job')
        seconds=protocol.expected_timeout(fid,expected[fid]['expected_exit'])
    else:
        require(plan['lane']=='broader' and plan['entry'] in ('check','check_np') and plan['role'] in ('native','reference'),'invalid broader job')
        seconds=120 if plan['role']=='reference' else 60
    return {'child_timeout_seconds':seconds,'timeout_seconds':seconds+30,'rss_cap_bytes':8*GIB,'reserve_bytes':7*GIB,
            'sampling_seconds':0.1,'admission':'headroom >= RSS cap + reserve',
            'live':'headroom >= reserve; summed process-group RSS <= cap',
            'warning':'sampling is not an allocation reservation or hard cgroup limit'}

def outer_policy(plan,catalogue):
    result=profile(plan,catalogue).copy();result.pop('child_timeout_seconds')
    return result

def validate_plan(plan,path,plan_sha,catalogue,worker_path):
    protocol.digest(plan_sha)
    require(type(plan) is dict and plan.get('schema')=='native_followon_single_job_plan_v1','job-plan schema')
    require(plan.get('proof_acceptance') is False and plan.get('full_port_complete') is False,'plan acceptance boundary')
    require(type(plan.get('job_id')) is str and re.fullmatch('[a-z0-9][a-z0-9_-]{0,95}',plan['job_id']),'job identifier')
    output=absolute(plan['output']);evidence=absolute(plan['evidence'])
    require(output.is_relative_to(PROOF/'native-followon-attempts-v1') and output!=PROOF/'native-followon-attempts-v1','output outside phase roots')
    require(evidence.is_relative_to(PROOF/'native-followon-jobs-v1') and evidence!=PROOF/'native-followon-jobs-v1','runner evidence outside roots')
    require(output.name==evidence.name==plan['job_id'],'job/output/evidence identifiers differ')
    require(plan.get('cwd')==str(ROOT) and plan.get('cache_hit') is False,'wrong cwd or cache reuse')
    require(type(plan.get('pin_variants')) is int and plan['pin_variants']==3,'three pin variants required')
    required_controls={'runner','worker','runtime','protocol','python'}
    require(type(plan.get('controls')) is dict and set(plan['controls'])==required_controls,'complete exact controls required')
    fixed={'runner':(str(CLOUD/'linux_job.py'),RUNNER_SHA),'worker':(str(worker_path),sha(worker_path)),
           'runtime':(str(Path(__file__).resolve()),sha(__file__)),'protocol':(str(CLOUD/'native_followon_protocol_v1.py'),PROTOCOL_SHA)}
    for name,(wanted_path,wanted_sha) in fixed.items():
        require(plan['controls'][name]=={'path':wanted_path,'sha256':wanted_sha},'control differs: '+name)
    inputs=plan.get('inputs')
    require(type(inputs) is dict and inputs,'complete input hash map required')
    for name,digest in inputs.items():absolute(name);protocol.digest(digest)
    required={}
    for item in [*plan['controls'].values(),plan['binary'],plan['fixture'],plan['artifact_preflight']]:
        require(type(item) is dict and set(item)=={'path','sha256'},'exact file descriptor required')
        absolute(item['path']);protocol.digest(item['sha256'])
        required[item['path']]=item['sha256']
    required[str(CLOUD/'native-followon-fixture-catalogue-v1.json')]=protocol.CATALOGUE_SHA
    require(type(plan.get('prerequisite_audits')) is dict and set(plan['prerequisite_audits'])=={'conleche','conagua'},'both actual audit anchors required')
    for item in plan['prerequisite_audits'].values():
        require(type(item) is dict and set(item)=={'path','sha256'},'actual audit file descriptor required')
        absolute(item['path']);protocol.digest(item['sha256']);required[item['path']]=item['sha256']
    require(type(plan.get('elf_dependencies')) is list and bool(plan['elf_dependencies']),'exact runtime ELF dependencies required')
    seen=set()
    for item in plan['elf_dependencies']:
        require(type(item) is dict and set(item)=={'path','sha256'},'ELF dependency descriptor required')
        absolute(item['path']);protocol.digest(item['sha256'])
        require(item['path'] not in seen,'duplicate ELF dependency');seen.add(item['path']);required[item['path']]=item['sha256']
    require(all(inputs.get(p)==h for p,h in required.items()),'required inputs absent or mismatched')
    require(str(path) not in inputs,'job plan must be bound separately, without a circular hash')
    require(not any(absolute(p).is_relative_to(output) or absolute(p).is_relative_to(evidence) for p in inputs),'input overlaps outputs/evidence')
    require(plan.get('child_argv')==expected_child(plan),'single child argv differs from fixed recipe')
    require(plan.get('environment')==child_environment(output),'child environment differs')
    require(plan.get('policy')==profile(plan,catalogue),'resource profile differs')
    require(plan.get('catalogue_sha256')==protocol.CATALOGUE_SHA,'catalogue identity differs')
    return output,evidence

def worker_argv(plan,path,plan_sha):
    return [plan['controls']['python']['path'],'-I','-B',plan['controls']['worker']['path'],
            '--plan',str(path),'--plan-sha256',plan_sha]

def expected_inputs(plan,path,plan_sha):
    return {**plan['inputs'],str(path):plan_sha}

def expected_outputs(plan):
    output=Path(plan['output'])
    return [str(output/name) for name in ('raw-outcome.json','stdout.bin','stderr.bin')]

def runner_argv(plan,path,plan_sha):
    argv=[plan['controls']['python']['path'],'-I','-B',plan['controls']['runner']['path'],
          '--cwd',str(ROOT),'--evidence',plan['evidence'],'--timeout',str(plan['policy']['timeout_seconds']),
          '--rss-gib','8','--reserve-gib','7','--lock',str(LOCK)]
    for name in sorted(expected_inputs(plan,path,plan_sha)):argv.extend(['--input',name])
    for name in expected_outputs(plan):argv.extend(['--output',name])
    return argv+['--']+worker_argv(plan,path,plan_sha)

def verify_parent_snapshot(plan,path,plan_sha,catalogue,argv,parent,self_info,lock_key,locks,request):
    require(argv==runner_argv(plan,path,plan_sha),'noncanonical or unexpected parent argv')
    require(self_info['ppid']==parent['pid'] and self_info['pgrp']==self_info['pid'],'not a direct runner session leader')
    owned=False
    for line in locks.splitlines():
        fields=line.split()
        if len(fields)>=6 and fields[1:4]==['FLOCK','ADVISORY','WRITE'] and fields[4]==str(parent['pid']):
            major,minor,inode=fields[5].split(':')
            owned|=(int(major,16),int(minor,16),int(inode))==lock_key
    require(owned,'direct parent does not own the exact shared lock')
    require(type(request.get('schema')) is int and request['schema']==1 and request.get('status')=='not_started','unexpected raw runner request')
    require(request.get('command')==worker_argv(plan,path,plan_sha) and request.get('cwd')==str(ROOT),'runner request command differs')
    require(request.get('inputs')==expected_inputs(plan,path,plan_sha) and request.get('expected_outputs')==expected_outputs(plan),'runner request input/output contract differs')
    require(request.get('policy')==outer_policy(plan,catalogue) and request.get('runner_sha256')==RUNNER_SHA,'runner request policy/source differs')
    require(request.get('executable')==plan['controls']['python'],'runner Python executable differs')
    return {'runner_pid':parent['pid'],'runner_start_ticks':parent['start_ticks'],
            'worker_pid':self_info['pid'],'worker_start_ticks':self_info['start_ticks'],'lock_key':list(lock_key)}

def process_info(pid,proc=Path('/proc')):
    try:raw=(proc/str(pid)/'stat').read_text()
    except (FileNotFoundError,ProcessLookupError):return None
    fields=raw[raw.rfind(')')+2:].split()
    return {'pid':pid,'state':fields[0],'ppid':int(fields[1]),'pgrp':int(fields[2]),'start_ticks':int(fields[19])}

def processes(proc=Path('/proc')):
    result={}
    for path in proc.iterdir():
        if path.name.isdigit():
            value=process_info(int(path.name),proc)
            if value is not None:result[value['pid']]=value
    return result

def descendant_gate(table,parent,worker,child=None):
    require(parent['pid'] in table and table[parent['pid']]['start_ticks']==parent['start_ticks'],'runner disappeared/reused')
    require(worker['pid'] in table and table[worker['pid']]['start_ticks']==worker['start_ticks'],'worker disappeared/reused')
    descendants={parent['pid']}
    while True:
        extra={pid for pid,row in table.items() if row['ppid'] in descendants}
        if extra<=descendants:break
        descendants|=extra
    # Include unrelated-looking members of this owned process group as well.
    descendants|={pid for pid,row in table.items() if row['pgrp']==worker['pid']}
    allowed={parent['pid'],worker['pid']}
    if child is not None:
        allowed.add(child['pid'])
        require(child['pid'] in table and table[child['pid']]['start_ticks']==child['start_ticks'] and
                table[child['pid']]['ppid']==worker['pid'] and table[child['pid']]['pgrp']==worker['pid'],'child identity/group changed')
    unexpected=[table[pid] for pid in sorted(descendants-allowed)]
    require(not unexpected,'unexpected live OR zombie descendant/group member: '+repr(unexpected))
    return [table[pid] for pid in sorted(descendants-{parent['pid']})]
