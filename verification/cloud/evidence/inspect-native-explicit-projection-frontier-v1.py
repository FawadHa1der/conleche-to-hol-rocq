"""Repository-buffer-only context/facet frontier, without runtime facts."""
import collections
import contextlib
import copy
import dataclasses
import fcntl
import functools
import hashlib
import io
import json
import math
import os
from pathlib import Path
import re
import socket
import subprocess
import sys
import tomllib
import types
from unittest.mock import patch

C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
CAP = C/'evidence/native-explicit-header-census-v1'
NEW = C/'evidence/native-explicit-projection-input-capture-v1'
OUT = C/'evidence/native-explicit-projection-frontier-v1'
PINS = {
 'native_helper_artifact_contract_v2.py':'18bfac8d55c5d6bcacc35a387d743f16f82f7c84addf5a4995002d4fee081133',
 'native_helper_context_resolution_v1.py':'9cff444b94d77333f00a90c98e2c7f4a0358ce8679a6367f3a9150b63f1f485e',
 'native_helper_semantics_core_v2.py':'072ce3a995bcf0052df53a2e155a6cee70242ce0609eb04084cec14a1f1b108b',
 'native_helper_setup_trace_semantics_v3.py':'323b319f03907060fdc0c64ab4026d25c8ec7bd0265d30b8cacc58c2bb7160d4',
 'native-explicit-target-workflow-design-v1.json':'df26a4aaaacf3660f2f39cd2fa1edf5d2992b304f7ab504c09214b659e78853e',
 'native-explicit-target-workflow-root-design-review-v1.json':'d7d9922000fcbf2881297fb3335eb851fb660a75934f37076765de8f46897993',
 'evidence/native-explicit-projection-input-capture-v1/manifest.json':'094bace6972ef16d357f91f470061aaeb628c04adc701ffcaf3a7c1266661016',
 'evidence/native-explicit-header-census-v1/manifest.json':'279e3e6b81022dfcb16046ac5a1024123ff0617429c74032ce9cd2b110652eb1',
}
READS = {}
FORBIDDEN = []

def require(ok, why):
    if not ok:
        raise ValueError(why)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def read(path, expected=None):
    require(path.is_relative_to(C) and path.resolve() == path,'repository-only source read')
    before = path.stat()
    raw = path.read_bytes()
    after = path.stat()
    fields = lambda s:[s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns]
    require(fields(before) == fields(after) and before.st_nlink == 1,'retained source identity')
    digest = sha(raw)
    require(expected is None or digest == expected,'retained digest: '+str(path))
    row = dict(sha256=digest,bytes=len(raw),identity=fields(before))
    require(str(path) not in READS or READS[str(path)] == row,'input changed')
    READS[str(path)] = row
    return raw

def deny(name):
    def refusal(*a,**kw):
        FORBIDDEN.append(name)
        raise RuntimeError('forbidden source projection operation '+name)
    return refusal

@contextlib.contextmanager
def guard():
    names = ['builtins.open','io.open','os.open','os.stat','os.lstat','os.scandir','os.listdir','os.walk','os.readlink',
        'os.mkdir','os.makedirs','os.unlink','os.remove','os.rename','os.replace','os.chmod','os.chown','os.link','os.symlink',
        'os.system','os.fork','os.posix_spawn','os.kill','os.killpg','os.waitpid',
        'subprocess.Popen','subprocess.run','subprocess.call','subprocess.check_call','subprocess.check_output',
        'fcntl.flock','fcntl.lockf','socket.socket','socket.create_connection']
    with contextlib.ExitStack() as stack:
        for name in names:
            stack.enter_context(patch(name,side_effect=deny(name)))
        yield

def load(name, raw):
    module = types.ModuleType(name)
    module.__file__ = str(C/(name+'.py'))
    sys.modules[name] = module
    exec(compile(raw,module.__file__,'exec'),module.__dict__)
    return module

def run():
    read(Path(__file__).resolve())
    controls = {name:read(C/name,digest) for name,digest in PINS.items()}
    manifests = {CAP:json.loads(controls['evidence/native-explicit-header-census-v1/manifest.json']),
                 NEW:json.loads(controls['evidence/native-explicit-projection-input-capture-v1/manifest.json'])}
    design = json.loads(controls['native-explicit-target-workflow-design-v1.json'])
    packages = {}
    for key,label in [('conleche','con-leche'),('conagua','con-agua'),('kraken','kraken')]:
        inv = json.loads(read(C/f'evidence/native-staging-v1/{label}-source-inventory.json'))
        base = NEW if key == 'kraken' else CAP
        buffers = {}
        for name in sorted(n for n in inv if n.endswith('.lean') or n == 'lakefile.toml'):
            rel = f'sources/{key}/{name}'
            require(manifests[base]['files'][rel]['sha256'] == inv[name],'snapshot inventory mismatch')
            buffers[name] = read(base/rel,inv[name])
        configs = {name:read(NEW/f'sources/{key}/{name}',inv[name]) for name in ['lake-manifest.json','lean-toolchain']}
        root = 'SOURCE/'+('con-agua/.lake/packages/Kraken' if key == 'kraken' else label)
        packages[key] = dict(root=root,inventory=inv,config=buffers['lakefile.toml'],
                             sources={n:b for n,b in buffers.items() if n.endswith('.lean')})
    results = []
    with guard():
        cat = load('native_helper_artifact_contract_v2',controls['native_helper_artifact_contract_v2.py'])
        context = load('native_helper_context_resolution_v1',controls['native_helper_context_resolution_v1.py'])
        core = load('native_helper_semantics_core_v2',controls['native_helper_semantics_core_v2.py'])
        sem = load('native_helper_setup_trace_semantics_v3',controls['native_helper_setup_trace_semantics_v3.py'])
        with contextlib.ExitStack() as stack:
            stack.enter_context(patch.object(sem,'ToolFacts',side_effect=deny('ToolFacts')))
            for method in ['derive_trace','derive_outputs','check_trace','check_setup','_bytes','_lean','_platform']:
                stack.enter_context(patch.object(sem.Semantics,method,side_effect=deny(method)))
            for key,version,keys in [('conleche','4.35.0',['conleche']),('conagua','4.37.0-nightly-2026-10-20',['conagua','kraken'])]:
                inputs = {k:packages[k] for k in keys}
                catalog = cat.Catalog(version,inputs,[])
                local = {k[1] for k in catalog.modules}
                catalog.external = {n for m in catalog.modules.values() for n in m.imports if n not in local}
                names = design['standalone_ordered_cli_target_vector' if key == 'conleche' else 'nightly_ordered_cli_target_vector']
                targets = [(key,'executable' if (key,n) in catalog.executables else 'library' if (key,cat.dotted(n)) in catalog.libraries else 'module',n) for n in names]
                resolution = context.resolve_contexts(catalog,targets)
                roots = {k:'/HYPOTHETICAL/'+('con-agua/.lake/packages/Kraken' if k == 'kraken' else 'con-leche' if k == 'conleche' else 'con-agua') for k in keys}
                model = sem.Semantics(version,inputs,targets,roots,artifact_bytes=None,tool_facts=None,capabilities=None)
                require(model._resolution == resolution,'context models disagree')
                setups = []
                for module in sorted(model.modules):
                    value = model.modules[module]
                    setups.append(dict(key=[module[0],'.'.join(module[1])],context=list(value.context),source=value.source,
                        source_sha256=sha(value.raw),source_display_path=model.source_path(module),setup=model.derive_setup(module)))
                branches = []
                for hypothetical in [False,True]:
                    registry = cat.artifact_registry(catalog,targets,{k:hypothetical for k in keys})
                    rows = [dict(path=path,owner=spec.owner,kind=spec.kind,ext=spec.ext,required=spec.required,target=spec.target)
                            for path,spec in sorted(registry['artifacts'].items())]
                    branches.append(dict(hypothetical_LLVM_capability=hypothetical,actual_capability_observation=None,
                        artifact_count=len(rows),job_count=len(registry['jobs']),jobs=sorted(registry['jobs']),
                        reasons=[dict(job=j,reasons=sorted(rs)) for j,rs in sorted(registry['reasons'].items())],artifacts=rows))
                profiles = [p for p in resolution['contexts'] if tuple(p[k] for k in ['kind','package','library_name']) in {tuple(r['context']) for r in resolution['module_contexts']}]
                module_names = [r['key'][1] for r in resolution['module_contexts']]
                results.append(dict(workspace=key,version=version,targets=targets,hypothetical_roots=roots,
                    catalog_module_count=len(catalog.modules),source_module_count=len(resolution['module_contexts']),
                    source_contexts=resolution,projected_setups=setups,hypothetical_registries=branches,
                    Challenge_reached='ConLeche.Challenge' in module_names,
                    reached_shared_libraries=[r for r in resolution['reached_libraries'] if r['category']=='shared'],
                    reached_precompile_profiles=[p for p in profiles if any(p[f] for f in ['precompileModules','precompileImports','precompileLibrary'])],
                    reached_needs=[dict(context=[p[k] for k in ['kind','package','library_name']],needs=p['needs']) for p in profiles if p['needs']],
                    checker_s_reached=any('checker_s' in p['needs'] for p in profiles)))
        require(not FORBIDDEN,'forbidden operation attempted')
    for name,row in list(READS.items()):
        read(Path(name),row['sha256'])
    OUT.mkdir(exist_ok=False)
    result = dict(schema='native_explicit_projection_frontier_v1',workspaces=results,
        retained_inputs=READS,all_retained_inputs_unchanged=True,forbidden_calls=FORBIDDEN,
        artifact_recipe_context_facet_frontier_only=True,complete_input_tree_recipes=False,
        complete_whole_filesystem_registry=False,audit_import_closure_complete=False,
        actual_ToolFacts=None,actual_capabilities=None,actual_providers=None,actual_registry=None,
        implementation_authorized=False,native_execution_authorized=False,proof_acceptance=False,runtime_acceptance=False,
        old_D_satisfied=False,full_port_complete=False)
    raw=(json.dumps(result,indent=2,sort_keys=True)+'\n').encode()
    with (OUT/'frontier.json').open('xb') as f:f.write(raw)
    (OUT/'frontier.json').chmod(0o444)
    print(json.dumps(dict(sha256=sha(raw),retained_input_count=len(READS),
        workspaces=[{k:w[k] for k in ['workspace','catalog_module_count','source_module_count','Challenge_reached','reached_shared_libraries','reached_precompile_profiles','reached_needs','checker_s_reached']}|
                    dict(branch_counts=[dict(cap=b['hypothetical_LLVM_capability'],artifacts=b['artifact_count'],jobs=b['job_count']) for b in w['hypothetical_registries']],nonlocal_names=w['source_contexts']['nonlocal_import_names']) for w in results]),indent=2))

if __name__ == '__main__':
    run()
