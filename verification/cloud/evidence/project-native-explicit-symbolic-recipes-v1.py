"""Produce symbolic build-output recipes from frozen repository source buffers.

No actual tools, artifacts, ToolFacts, providers, process observations or locks.
The resulting build-output projection is not a complete filesystem registry.
"""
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
OUT = C/'evidence/native-explicit-symbolic-projection-v1'
FRONTIER = C/'evidence/native-explicit-projection-frontier-v1/frontier.json'
FRONTIER_SHA = '2a8fd2cc0391f11f13d7ce4215c99192764487f68fd92853c50fafa12b04ce60'
READS = {}
DENIED = []

def require(ok, why):
    if not ok:
        raise ValueError(why)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def read(path, expected=None):
    require(path.is_relative_to(C) and path.resolve() == path,'retained repository input only')
    fields = lambda s:[s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns]
    before = fields(path.stat()); raw = path.read_bytes()
    require(fields(path.stat()) == before and before[3] == 1,'retained input identity')
    digest = sha(raw)
    require(expected is None or digest == expected,'pinned input mismatch: '+str(path))
    row = dict(sha256=digest,bytes=len(raw),identity=before)
    require(str(path) not in READS or READS[str(path)] == row,'input changed during projection')
    READS[str(path)] = row
    return raw

def load(name, raw):
    m = types.ModuleType(name);m.__file__ = str(C/(name+'.py'));sys.modules[name] = m
    exec(compile(raw,m.__file__,'exec'),m.__dict__)
    return m

def denied(name):
    def stop(*a,**kw):
        DENIED.append(name)
        raise RuntimeError('forbidden actual operation '+name)
    return stop

@contextlib.contextmanager
def pure():
    names = ['builtins.open','io.open','os.open','os.stat','os.lstat','os.listdir','os.scandir','os.walk',
        'os.readlink','os.mkdir','os.makedirs','os.unlink','os.rename','os.replace','os.chmod','os.link','os.symlink',
        'subprocess.Popen','subprocess.run','subprocess.call','subprocess.check_call','subprocess.check_output',
        'os.system','os.fork','os.posix_spawn','os.kill','os.killpg','os.waitpid',
        'fcntl.flock','fcntl.lockf','socket.socket','socket.create_connection']
    with contextlib.ExitStack() as stack:
        for name in names:stack.enter_context(patch(name,side_effect=denied(name)))
        yield

def describe(job):
    kind,key,facet = job
    return kind+':'+key[0]+':'+('.'.join(key[1]) if type(key[1]) in [tuple,list] else key[1])+':'+facet

def descriptor_paths(value, prefix=()):
    if type(value) is dict and value.get('recipe') == 'lowercase_16_digit_hex_hash_then_exact_suffix':
        return {value['canonical_path']:list(prefix)}
    result = {}
    if type(value) is dict:
        for key,item in value.items():result.update(descriptor_paths(item,prefix+(key,)))
    elif type(value) is list:
        for i,item in enumerate(value):result.update(descriptor_paths(item,prefix+(i,)))
    return result

def run():
    read(Path(__file__).resolve())
    raw = read(FRONTIER,FRONTIER_SHA); frontier = json.loads(raw)
    buffers = {name:read(Path(name),r['sha256']) for name,r in frontier['retained_inputs'].items()}
    lift_source = read(C/'native_explicit_symbolic_recipes_v1.py')
    bounds = read(C/'NATIVE_EXPLICIT_TARGET_PROJECTION_BOUNDS_V1.md')
    packages = {}
    for key,label in [('conleche','con-leche'),('conagua','con-agua'),('kraken','kraken')]:
        inv = json.loads(buffers[str(C/f'evidence/native-staging-v1/{label}-source-inventory.json')])
        cap = C/('evidence/native-explicit-projection-input-capture-v1' if key == 'kraken' else 'evidence/native-explicit-header-census-v1')
        get = lambda name:buffers[str(cap/f'sources/{key}/{name}')]
        packages[key] = dict(root='SOURCE/'+('con-agua/.lake/packages/Kraken' if key == 'kraken' else label),
            inventory=inv,config=get('lakefile.toml'),sources={n:get(n) for n in inv if n.endswith('.lean')})
    reports = []
    with pure():
        cat = load('native_helper_artifact_contract_v2',buffers[str(C/'native_helper_artifact_contract_v2.py')])
        context = load('native_helper_context_resolution_v1',buffers[str(C/'native_helper_context_resolution_v1.py')])
        core = load('native_helper_semantics_core_v2',buffers[str(C/'native_helper_semantics_core_v2.py')])
        sem = load('native_helper_setup_trace_semantics_v3',buffers[str(C/'native_helper_setup_trace_semantics_v3.py')])
        lifted = load('native_explicit_symbolic_recipes_v1',lift_source)
        fixtures = lifted.constant_fixture_checks(core)
        with patch.object(sem,'ToolFacts',side_effect=denied('ToolFacts construction')):
            for w in frontier['workspaces']:
                workspace = w['workspace']; keys = ['conleche'] if workspace == 'conleche' else ['conagua','kraken']
                inputs = {k:packages[k] for k in keys}
                pool = lifted.Pool(workspace)
                with lifted.lift(core,sem,pool) as RecipeSemantics:
                    model = RecipeSemantics(w['version'],inputs,w['targets'],w['hypothetical_roots'],
                        artifact_bytes=None,tool_facts=None,capabilities=None)
                    require(model._resolution == w['source_contexts'],'rederived context differs')
                    require(model._tool_facts is None and not model._artifact_bytes and model._capabilities is None,'invented runtime bindings')
                    setups = {tuple(row['key']):row for row in w['projected_setups']}
                    for key,mod in model.modules.items():
                        row=setups[key[0],'.'.join(key[1])]
                        require(model.derive_setup(key)==row['setup'] and sha(mod.raw)==row['source_sha256'],'rederived setup/source differs')
                    producer_rows = {}
                    virtual = []
                    for job in w['hypothetical_registries'][0]['jobs']:
                        kind,key,facet=job
                        if kind=='library':
                            require(facet=='ir','unreviewed shared library producer')
                            virtual.append(dict(job=job,kind='virtual_library_IR_aggregation',
                                own_outputs=[],own_saved_trace=None,
                                members=[r['key'] for r in w['source_contexts']['module_contexts'] if r['context']==['library',key[0],'.'.join(key[1])]],
                                scheduling_order_claimed=False))
                            continue
                        typed=(key[0],tuple(key[1]) if type(key[1]) is list else key[1])
                        family='module' if facet=='ir' else 'object' if facet=='object' else 'executable' if facet=='exe' else None
                        require(family is not None,'unselected producer family')
                        tree=model.derive_trace(family,typed)
                        deps=[]
                        if family=='module':
                            mod=model.modules[typed]
                            for i,imp in enumerate(mod.header.imports):
                                child=model._local(imp.name)
                                deps.append(dict(index=i,kind='flagged_import',name=list(imp.name),
                                    exported=imp.exported,meta=imp.meta,all=imp.all,
                                    local_key=None if child is None else [child[0],'.'.join(child[1])],
                                    local_IR_producer=None if child is None else 'module:'+child[0]+':'+'.'.join(child[1])+':ir',
                                    external_resolution_required=child is None))
                        elif family=='object':
                            deps=[dict(index=0,kind='generated_C',canonical_path=model.artifact_path(typed,'c'),
                                       producer='module:'+typed[0]+':'+'.'.join(typed[1])+':ir')]
                        else:
                            exe=model._catalog.executables[typed]
                            root=(typed[0],core.module_name(exe.get('root',exe['name'])))
                            deps=[dict(index=i,kind='exported_C_object',key=[k[0],'.'.join(k[1])],
                                       canonical_path=model.artifact_path(k,'c.o.export'),
                                       producer='module:'+k[0]+':'+'.'.join(k[1])+':object')
                                  for i,k in enumerate((root,)+model._transitive(root))]
                        producer_rows[describe(job)]=dict(job=job,family=family,
                            context=None if family=='executable' else list(model.modules[typed].context),
                            ordered_source_dependencies=deps,trace_root=tree.identifier,
                            dependency_hash_expression=tree.hash.index,actual_depHash=None,
                            original_formula='native_helper_setup_trace_semantics_v3.Semantics.derive_trace')
                    branches=[]
                    for oldbranch in w['hypothetical_registries']:
                        hypothetical=oldbranch['hypothetical_LLVM_capability']
                        require(type(hypothetical) is bool,'primitive hypothetical capability')
                        # The unchanged constructor's complete, uniform primitive
                        # map condition is rechecked here. Only output shape uses
                        # this map; source contexts and trace formulas do not.
                        variant=copy.copy(model)
                        variant._capabilities=types.MappingProxyType({k:hypothetical for k in keys})
                        require(set(variant._capabilities)==set(inputs) and len(set(variant._capabilities.values()))==1,'hypothetical workspace map')
                        output_recipes={}
                        for ident,row in producer_rows.items():
                            kind,key,facet=row['job']; typed=(key[0],tuple(key[1]) if type(key[1]) is list else key[1])
                            output_recipes[ident]=variant.derive_outputs(row['family'],typed)
                        companions=collections.defaultdict(list)
                        records=[]
                        for oldrow in oldbranch['artifacts']:
                            pkg=oldrow['owner'][1][0]; prefix=packages[pkg]['root']
                            require(oldrow['path'].startswith(prefix+'/'),'source registry package prefix')
                            tail=oldrow['path'][len(prefix):]
                            path=w['hypothetical_roots'][pkg]+tail
                            literal=model._display_dirs[pkg]+tail
                            ident=describe(oldrow['owner'])
                            require(ident in producer_rows,'unbound artifact producer')
                            companions[ident].append(path)
                            positions=descriptor_paths(output_recipes[ident])
                            sidecar=None
                            if oldrow['target'] is not None:
                                require(oldrow['target'].startswith(prefix+'/'),'sidecar target package')
                                sidecar=w['hypothetical_roots'][pkg]+oldrow['target'][len(prefix):]
                            target=sidecar or path
                            records.append(dict(package=pkg,producer=ident,job=oldrow['owner'],
                                context=producer_rows[ident]['context'],facet=oldrow['owner'][2],
                                canonical_path=path,literal_path=literal,kind=oldrow['kind'],extension=oldrow['ext'],
                                required=oldrow['required'],sidecar_target=sidecar,
                                descriptor_position=positions.get(target),
                                ordered_dependency_recipe=ident,trace_root=producer_rows[ident]['trace_root'],
                                actual_content_hash=None))
                        paths={r['canonical_path'] for r in records}
                        require(len(paths)==oldbranch['artifact_count'],'artifact path uniqueness')
                        for ident,recipe in output_recipes.items():
                            require(set(descriptor_paths(recipe))<=paths,'descriptor outside expected registry')
                        branches.append(dict(hypothetical_LLVM_capability=hypothetical,
                            actual_capability_observation=None,artifact_count=len(records),artifact_rows=records,
                            required_companion_sets=dict(companions),output_descriptor_recipes=output_recipes))
                    all_paths={r['canonical_path'] for b in branches for r in b['artifact_rows']}
                    for node in pool.hash_nodes:
                        if node['op']=='selected_file_hash':
                            require(node['parameter']['canonical_path'] in all_paths,'unregistered symbolic artifact input')
                    reports.append(dict(workspace=workspace,version=w['version'],targets=w['targets'],
                        hypothetical_roots=w['hypothetical_roots'],source_contexts=w['source_contexts'],
                        source_only_setups=w['projected_setups'],virtual_aggregation_jobs=virtual,
                        producers=producer_rows,branches=branches,recipes=pool.frozen(),
                        local_reachability=dict(Challenge=w['Challenge_reached'],shared=w['reached_shared_libraries'],
                            precompile=w['reached_precompile_profiles'],needs=w['reached_needs'],checker_s=w['checker_s_reached']),
                        nonlocal_literal_header_names=w['source_contexts']['nonlocal_import_names']))
        require(not DENIED,'forbidden operation attempted')
    for name,row in list(READS.items()):read(Path(name),row['sha256'])
    OUT.mkdir(exist_ok=False)
    result=dict(schema='native_explicit_symbolic_build_output_projection_v1',workspaces=reports,
        source_formula_lift_sha256=sha(lift_source),frontier_sha256=FRONTIER_SHA,
        retained_inputs=READS,all_retained_inputs_unchanged=True,forbidden_operations=DENIED,
        pure_integer_fixture_checks=fixtures,
        local_output_shapes_derived_under_frozen_supported_models=True,
        symbolic_ordered_input_tree_recipes=True,complete_whole_filesystem_registry=False,
        dynamic_import_or_installed_provider_closure_complete=False,audit_import_closure_complete=False,
        actual_ToolFacts=None,actual_provider_map=None,actual_capabilities=None,actual_artifacts=None,
        actual_build_or_freshness_or_theorem_receipts=None,old_D_satisfied=False,old_D_modified=False,
        failed_default_reclassified=False,native_execution_authorized=False,
        runtime_acceptance=False,proof_acceptance=False,full_port_complete=False)
    raw=(json.dumps(result,indent=2,sort_keys=True)+'\n').encode()
    with (OUT/'projection.json').open('xb') as f:f.write(raw)
    (OUT/'projection.json').chmod(0o444)
    print(json.dumps(dict(sha256=sha(raw),bytes=len(raw),retained_inputs=len(READS),
        fixtures=fixtures,workspaces=[dict(workspace=w['workspace'],producers=len(w['producers']),
            hash_nodes=len(w['recipes']['hash_nodes']),trace_nodes=len(w['recipes']['trace_nodes']),
            branch_artifact_counts=[b['artifact_count'] for b in w['branches']]) for w in reports]),indent=2))

if __name__=='__main__':
    run()
