#!/usr/bin/env python3
"""Contracts for fresh helper SOURCE staging, not a build or dispatcher.

The externally reviewed plan hash is an explicit trust anchor. No concrete plan
or resource approval is supplied by this module. Frozen default trees are read
only; all new source/config/log writes belong to a fresh separate run root.
"""
import sys
sys.dont_write_bytecode = True
import hashlib
import json
import math
import os
from pathlib import Path
import re
import stat
import tomllib
import types

CLOUD = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
ROOT = CLOUD.parents[1]
PROOF = ROOT.parent/'.proof-native'
FROZEN = {
    'native_followon_runtime_v1.py': 'c9d354c6e4269149c2cb17c3c563088230ca01dc7881e6caf8deb3a25d1852f1',
    'native_followon_coordinator_v1.py': 'c9a934aa5e12e2421e0f051fe0c5bd33e3a695b0811102a1ea0c50fb6d33be0c',
    'build_native_lean_core.py': 'f858d008d70dd93310332ecf31040f1ac9b18c3e8d22e1cbef8e898c65c4af88',
    'review_native_conleche_v2.py': 'df7e701cee75170e43471118bd8307778a8b910861f3453c219cb3e6225e62dc',
    'review_native_conagua.py': 'd6822f2384f38d50c82b0cfd4e1c4ac2da865e3a7f455fbb20d65b0cd226798c',
    'native_followon_protocol_v1.py': 'f6ae07ce209123cdcf7daf26965cd8810f33b6d4694a730616f7d65e9b20f73c',
    'linux_job.py': 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6',
}

def require(value, message):
    if not value: raise ValueError(message)

def sha(path):
    with Path(path).open('rb') as stream: return hashlib.file_digest(stream, 'sha256').hexdigest()

def load(name, filename):
    path = CLOUD/filename; raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == FROZEN[filename], 'frozen helper changed: '+filename)
    module = types.ModuleType(name); module.__file__ = str(path)
    exec(compile(raw, str(path), 'exec'), module.__dict__)
    require(sha(path) == FROZEN[filename], 'helper changed during load')
    return module

r = load('helper_staging_runtime', 'native_followon_runtime_v1.py')
core = load('helper_staging_core_checks', 'build_native_lean_core.py')
defaults = load('helper_staging_default_prerequisites', 'native_followon_coordinator_v1.py')
MEMORY = load('helper_staging_memory_checks', 'review_native_conleche_v2.py')
NEW_FILES = ('native_helper_stage_contract_v1.py', 'stage_native_helpers_v1.py',
             'prepare_native_helper_stage_v1.py', 'review_native_helper_stage_v1.py')
SOURCE = CLOUD/'evidence/native-staging-v1'
TOOLS = CLOUD/'evidence/native-toolchain-v1'/core.INSTALL_DIRECTORY
PROTECTED = PROOF/'native-builds/v1'
RUNS = PROOF/'native-followon-builds/v1'
JOBS = PROOF/'native-helper-staging-jobs-v1'
PLANS = PROOF/'native-helper-staging-plans-v1'
GIT = Path('/usr/bin/git')
TARGETS = {'conleche': ['ConLecheTests'], 'conagua': [
    'ConAgua.Checker.Prog','ConAgua.Checker.ProgTab','ConAgua.Checker.ProgI',
    'ConAgua.Compiler.Run','ConAgua.Compiler.Abi','ConAgua.AsmFile.CrossCheck',
    'ConAgua.E2E.Check','ConRon.Dump.Pins','romgen','e2e-l','e2e-ref','e2e-diff']}

def profile(name):
    return core.KRAKEN if name == 'Kraken' else core.PROFILES[name]

def projects(run):
    return {'conleche': run/'con-leche', 'conagua': run/'con-agua',
            'Kraken': run/'con-agua/.lake/packages/Kraken'}

def origins():
    return projects(PROTECTED)

def stage_policy():
    # A proposal only. An exact concrete plan still needs external review.
    return {'timeout_seconds':1800, 'rss_cap_bytes':2*1024**3,'reserve_bytes':7*1024**3,
            'sampling_seconds':0.1,'admission':'headroom >= RSS cap + reserve',
            'live':'headroom >= reserve; summed process-group RSS <= cap',
            'warning':'sampling is not an allocation reservation or hard cgroup limit'}

def descriptor(item):
    require(type(item) is dict and set(item)=={'path','sha256'}, 'exact file descriptor required')
    r.absolute(item['path']); r.protocol.digest(item['sha256'])
    return item

def metadata_inputs():
    result = {str(CLOUD/name):digest for name,digest in FROZEN.items()}
    for name in NEW_FILES: result[str(CLOUD/name)] = sha(CLOUD/name)
    result[str(CLOUD/'native-helper-isolation-source-plan-v1.json')] = '3f9ea57c7c633be71b8c8f2ded9f8bb9284617a7f895ea5b28e71e8b4ebacab9'
    for name in ('conleche','conagua','Kraken'):
        p=profile(name); filename='kraken' if name=='Kraken' else p['project']
        result[str(SOURCE/(filename+'-source-inventory.json'))]=p['source_sha']
    result[str(TOOLS/'receipt.json')]=core.INSTALL_RECEIPT_SHA
    # Frozen receipt authenticates the uncompressed inventories; raw runner
    # input hashes bind the exact compressed byte containers as well.
    for name in ('conleche','conagua'):
        result[str(TOOLS/(name+'-inventory.json.gz'))]=sha(TOOLS/(name+'-inventory.json.gz'))
    return result

def validate_plan(plan, path, digest):
    path=r.absolute(str(path)); r.protocol.digest(digest)
    require(path.parent==PLANS and path.suffix=='.json', 'plan outside canonical plans root')
    require(type(plan) is dict and plan.get('schema')=='native_helper_source_stage_plan_v1', 'wrong staging schema')
    run_id=plan.get('run_id')
    require(type(run_id) is str and re.fullmatch('[a-z0-9][a-z0-9_-]{0,95}',run_id), 'invalid run ID')
    run=RUNS/run_id; evidence=JOBS/run_id
    require(plan.get('run')==str(run) and plan.get('evidence')==str(evidence), 'noncanonical new run/evidence paths')
    require(plan.get('cwd')==str(ROOT), 'wrong runner cwd')
    require(plan.get('policy')==stage_policy(), 'staging resource proposal differs')
    require(plan.get('targets')==TARGETS and plan.get('initial_project_artifact_reuse_count')==0 and
            type(plan['initial_project_artifact_reuse_count']) is int, 'helper roots/reuse contract differs')
    require(plan.get('proof_acceptance') is False and plan.get('full_port_complete') is False and
            plan.get('helper_builds_started') is False, 'staging is not build/proof acceptance')
    controls=plan.get('controls')
    require(type(controls) is dict and set(controls)=={'python','git','git_core','shell'}, 'exact Python/Git/helper/shell controls required')
    for item in controls.values(): descriptor(item)
    require(controls['python']['path']==str(Path(sys.executable).resolve()) and controls['git']['path']==str(GIT) and
            controls['git_core']['path']=='/usr/lib/git-core/git' and controls['shell']['path']=='/usr/bin/dash', 'wrong system tool executable')
    require(type(plan.get('default_audits')) is dict and set(plan['default_audits'])=={'conleche','conagua'}, 'both actual audits required')
    for item in plan['default_audits'].values(): descriptor(item)
    required=metadata_inputs()
    for item in [*controls.values(),*plan['default_audits'].values()]: required[item['path']]=item['sha256']
    configpins=plan.get('origin_git_configs')
    require(type(configpins) is dict and set(configpins)==set(origins()), 'all local origin Git config pins required')
    for name,item in configpins.items():
        descriptor(item)
        require(item['path']==str(origins()[name]/'.git/config'), 'wrong local acquisition config')
        required[item['path']]=item['sha256']
    require(plan.get('inputs')==required, 'staging input map incomplete or unexpected')
    require(str(path) not in required and all(not r.absolute(p).is_relative_to(run) and
            not r.absolute(p).is_relative_to(evidence) for p in required), 'input/output overlap')
    return run,evidence

def worker_argv(plan,path,digest):
    return [plan['controls']['python']['path'],'-I','-B',str(CLOUD/'stage_native_helpers_v1.py'),
            '--plan',str(path),'--plan-sha256',digest]

def inputs(plan,path,digest): return {**plan['inputs'],str(path):digest}
def outputs(plan): return [str(Path(plan['run'])/'control'/name) for name in ('stage.json','sources.json')]

def runner_argv(plan,path,digest):
    argv=[plan['controls']['python']['path'],'-I','-B',str(CLOUD/'linux_job.py'),
          '--cwd',str(ROOT),'--evidence',plan['evidence'],'--timeout','1800','--rss-gib','2',
          '--reserve-gib','7','--lock',str(r.LOCK)]
    for name in sorted(inputs(plan,path,digest)): argv.extend(['--input',name])
    for name in outputs(plan): argv.extend(['--output',name])
    return argv+['--']+worker_argv(plan,path,digest)

def parent_snapshot(plan,path,digest,argv,parent,own,lock_key,locks,request):
    process_identity(parent);process_identity(own)
    require(parent['pid']!=own['pid'], 'parent/worker identity collision')
    require(len(lock_key)==3 and all(type(x) is int and x>=0 for x in lock_key) and lock_key[2]>0, 'invalid lock identity')
    require(argv==runner_argv(plan,path,digest), 'parent argv differs')
    require(own['ppid']==parent['pid'] and own['pgrp']==own['pid'], 'not direct guarded session leader')
    owned=False
    for line in locks.splitlines():
        fields=line.split()
        if len(fields)>=6 and fields[1:4]==['FLOCK','ADVISORY','WRITE'] and fields[4]==str(parent['pid']):
            major,minor,inode=fields[5].split(':')
            owned |= (int(major,16),int(minor,16),int(inode))==lock_key
    require(owned, 'parent does not own exact shared lock')
    expected={'command':worker_argv(plan,path,digest),'cwd':str(ROOT),'inputs':inputs(plan,path,digest),
              'expected_outputs':outputs(plan),'policy':stage_policy(),'runner_sha256':FROZEN['linux_job.py'],
              'executable':plan['controls']['python']}
    require(type(request.get('schema')) is int and request['schema']==1 and request.get('status')=='not_started', 'stale request')
    for key,value in expected.items(): require(request.get(key)==value, 'request contract differs: '+key)
    return {'runner_pid':parent['pid'],'runner_start_ticks':parent['start_ticks'],
            'worker_pid':own['pid'],'worker_start_ticks':own['start_ticks'],'lock_key':list(lock_key)}

def process_identity(row):
    require(type(row) is dict, 'process identity must be an object')
    for name in ('pid','ppid','pgrp','start_ticks'):
        require(type(row.get(name)) is int and row[name]>0, 'invalid process identity: '+name)
    require(row['pid']!=row['ppid'] and type(row.get('state')) is str and
            row['state'] in {'R','S','D','Z','T','t','X','x','K','W','P','I'}, 'invalid process parent/state')
    return row

def git_environment(control):
    # Applies to upload-pack and checkout descendants too; no inherited global
    # config, templates, hooks, filesystem monitor, pack hook or network transport.
    env={'PATH':'/usr/bin:/bin','HOME':str(control/'home'),'TMPDIR':str(control/'tmp'),
         'XDG_CONFIG_HOME':str(control/'config'),'LANG':'C.UTF-8','LC_ALL':'C.UTF-8',
         'GIT_CONFIG_NOSYSTEM':'1','GIT_CONFIG_GLOBAL':'/dev/null','GIT_TERMINAL_PROMPT':'0',
         'GIT_ALLOW_PROTOCOL':'file','GIT_CONFIG_COUNT':'4','GIT_EXEC_PATH':'/usr/lib/git-core'}
    for i,(key,value) in enumerate((('core.hooksPath','/dev/null'),('core.fsmonitor','false'),
                                  ('uploadpack.packObjectsHook',''),('core.alternateRefsCommand',''))):
        env['GIT_CONFIG_KEY_'+str(i)]=key;env['GIT_CONFIG_VALUE_'+str(i)]=value
    return env

def verify_git_tools(plan):
    for name in ('git','git_core','shell'):
        item=plan['controls'][name];r.verified_file(item['path'],item['sha256'])
    for name in ('git-upload-pack','git-index-pack','git-pack-objects'):
        path=Path('/usr/lib/git-core')/name
        require(path.is_symlink() and os.readlink(path)=='git' and path.resolve()==Path('/usr/lib/git-core/git'), 'Git helper alias differs')
    require(Path('/bin/sh').is_symlink() and os.readlink('/bin/sh')=='dash' and
            Path('/bin/sh').resolve()==Path('/usr/bin/dash'), 'system shell alias differs')

def clone_commands(name,origin,destination):
    p=profile(name)
    return [[str(GIT),'--no-optional-locks','clone','--no-local','--no-hardlinks','--no-checkout',
             '--no-tags','--template=',str(origin),str(destination)],
            [str(GIT),'--no-optional-locks','-C',str(destination),'checkout','--detach',p['commit']],
            [str(GIT),'--no-optional-locks','-C',str(destination),'remote','set-url','origin',p['origin']]]

def independent_git(root):
    root=r.safe(root); git=r.safe(root/'.git')
    require(git.is_dir(), 'independent real Git directory required')
    for name in ('commondir','objects/info/alternates','objects/info/http-alternates'):
        p=r.safe(git/name);require(not p.exists(), 'shared/partial Git storage requires review')
    for directory,dirs,names in os.walk(git,followlinks=False):
        for name in dirs: require(not (Path(directory)/name).is_symlink(), 'symlinked Git directory')
        for name in names:
            p=Path(directory)/name;st=p.lstat()
            require(stat.S_ISREG(st.st_mode) and st.st_nlink==1, 'nonregular or hardlinked Git file')
    return {'independent_git_directory':True,'alternates':False,'linked_worktree':False,'hardlinked_git_files':False,
            'shallow_history':(git/'shallow').exists()}

def source_inventory(name):
    p=profile(name);filename='kraken' if name=='Kraken' else p['project']
    return core.load_json_bytes(SOURCE/(filename+'-source-inventory.json'),p['source_sha'])

def source_state(run,fresh):
    result={}
    for name,project in projects(run).items():
        independent_git(project)
        inventory=source_inventory(name)
        row=core.verify_source(project,inventory,profile(name),name!='Kraken')
        actual=core.file_inventory(project,('.git','.lake','_tmp'))
        for relative in actual:
            require((project/relative).lstat().st_nlink==1, 'hardlinked project source')
        row['files']=actual;result[name]=row
    for name in ('conleche','conagua'):
        project=projects(run)[name];p=profile(name)
        require((project/'lean-toolchain').read_text().strip()==p['toolchain'], 'toolchain selector differs')
        manifest=r.protocol.strict_json((project/'lake-manifest.json').read_bytes())
        if name=='conleche': require(manifest['packages']==[], 'unexpected conleche dependency')
        else:
            packages=manifest['packages']
            require(len(packages)==1 and packages[0]['name']=='Kraken' and
                    packages[0]['rev']==core.KRAKEN['commit'] and packages[0]['url']==core.KRAKEN['origin'], 'Kraken manifest differs')
            require(r.protocol.strict_json((projects(run)['Kraken']/'lake-manifest.json').read_bytes())['packages']==[], 'Kraken transitive dependency')
        if fresh:
            core.require_fresh(project,name)
            tmp=r.safe(project/'_tmp')
            require(tmp.is_dir() and not any(tmp.iterdir()), 'private real empty _tmp required')
    return result

def tool_state():
    installation=core.load_json_bytes(TOOLS/'receipt.json',core.INSTALL_RECEIPT_SHA)
    result={}
    for name in ('conleche','conagua'):
        p=profile(name);inventory=core.load_json_bytes(TOOLS/(name+'-inventory.json.gz'),p['tool_inventory_sha'],compressed=True)
        result[name]=core.verify_distribution(PROOF/'native-tools',name,p,inventory,installation)
    return result

def helper_roots(name,config,sources):
    """Explicit selected roots; never mutates frozen default-target resolver."""
    require(config.get('defaultTargets')==profile(name)['targets'], 'pinned default declarations differ')
    libraries={row['name']:row for row in config['lean_lib']}
    executables={row['name']:row for row in config.get('lean_exe',[])}
    modules={};binaries=[]
    if name=='conleche':
        require(config.get('testDriver')=='ConLecheTests' and libraries['ConLecheTests'].get('srcDir')=='tests', 'test driver changed')
        library=libraries['ConLecheTests']
        candidates={path[len('tests/'):-5].replace('/','.') for path in sources
                    if path.startswith('tests/') and path.endswith('.lean')}
        for glob in library.get('globs',library.get('roots',['ConLecheTests'])):
            if glob.endswith(('.*','.+')):
                base=glob[:-2]
                matched={module for module in candidates if module.startswith(base+'.') or
                         (glob.endswith('.*') and module==base)}
            else:matched={glob} if glob in candidates else set()
            require(bool(matched),'empty selected test-library glob')
            for module in matched: modules[module]='tests/'+module.replace('.','/')+'.lean'
    else:
        for target in TARGETS[name]:
            module=executables[target].get('root',target) if target in executables else target
            directory=executables[target].get('srcDir','.') if target in executables else ('vendor/con-ron' if target=='ConRon.Dump.Pins' else '.')
            source=((directory+'/' if directory!='.' else '')+module.replace('.','/')+'.lean')
            require(source in sources, 'helper root has no exact source')
            if target=='ConRon.Dump.Pins':
                lib=libraries['ConRonArena']
                require(lib.get('srcDir')=='vendor/con-ron' and target in lib.get('roots',[]), 'vendored module ownership changed')
            elif target not in executables: require(target.startswith('ConAgua.'), 'unknown module ownership')
            modules[module]=source
            if target in executables:binaries.append('bin/'+target)
    require(all(source in sources for source in modules.values()), 'missing selected module sources')
    return {'targets':TARGETS[name],'module_sources':dict(sorted(modules.items())),
            'binaries':sorted(binaries),'scope':'explicit helper/test roots; dependencies resolved by future fresh Lake build',
            'dependency_closure_audited':False}

def json_write_exclusive(path,value):
    with Path(path).open('x') as stream:
        json.dump(value,stream,indent=2,sort_keys=True);stream.write('\n');stream.flush();os.fsync(stream.fileno())

def read_plan(path,digest):
    path=r.safe(path);plan=r.protocol.strict_json(r.read_verified(path,digest))
    validate_plan(plan,path,digest)
    return plan,path

def prerequisite_gate(plan):
    # Checks BOTH summaries before running either actual read-only audit. Never
    # synthesize a successful conagua result or treat source review as completion.
    return defaults.prerequisites(plan['default_audits'])
