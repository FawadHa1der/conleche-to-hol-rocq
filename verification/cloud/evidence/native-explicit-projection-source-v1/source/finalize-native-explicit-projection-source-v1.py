"""Bounded auxiliary recipes, source limits, and freeze for expanded projection.

Reads only retained repository JSON/source files. The lossless index is queried
without expanding setup maps or rewriting either large original calculation.
"""
from pathlib import Path
import ast
import hashlib
import json
import os

C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
OUT = C/'evidence/native-explicit-projection-source-v1'
INDEX = C/'evidence/native-explicit-projection-indexed-v1/projection.indexed.json'
INDEX_SHA = '575c51b7a9c53587935a70bf1da56fe0d3ca65f3740ea2b6b010af050081ce1d'

def require(ok, why):
    if not ok:raise ValueError(why)

def hash_file(path):
    h=hashlib.sha256();size=0
    with path.open('rb') as f:
        while True:
            raw=f.read(1024*1024)
            if not raw:break
            size+=len(raw);h.update(raw)
    return dict(bytes=size,sha256=h.hexdigest())

def save(path,value):
    raw=(json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
    with path.open('xb') as f:f.write(raw);f.flush();os.fsync(f.fileno())
    path.chmod(0o444)

class Indexed:
    def __init__(self,path):
        with path.open() as f:self.index=json.load(f)
        self.nodes=self.index['nodes'];self.cache={}
    def get(self,node,key):
        row=self.nodes[node];require(row[0]=='object','indexed object')
        return dict(row[1])[key]
    def array(self,node):
        row=self.nodes[node];require(row[0]=='array','indexed array');return row[1]
    def value(self,node):
        if node in self.cache:return self.cache[node]
        row=self.nodes[node];kind=row[0]
        if kind=='null':v=None
        elif kind in ['bool','integer','string']:v=row[1]
        elif kind=='float':v=float.fromhex(row[1])
        elif kind=='array':v=[self.value(i) for i in row[1]]
        elif kind=='object':v={k:self.value(i) for k,i in row[1]}
        else:raise ValueError('indexed node kind')
        self.cache[node]=v;return v
    def field(self,node,key):return self.value(self.get(node,key))

def parents(path):
    return [str(p) for p in Path(path).parents if str(p) not in ['/','.']]

def check_sidecar(target,known_paths):
    require(type(target) is str and target in known_paths,'hash target must be exact registered output')
    require(not target.endswith(('.hash','.trace')),'sidecars cannot target arbitrary repeated suffix families')

def run():
    require(hash_file(INDEX)['sha256']==INDEX_SHA,'index pin')
    indexed=Indexed(INDEX);root=indexed.index['root']
    retained=indexed.field(root,'retained_inputs')
    for name,row in retained.items():
        path=Path(name);require(path.is_relative_to(C) and path.resolve()==path,'repository retained input')
        require(hash_file(path)=={k:row[k] for k in ['bytes','sha256']},'retained input changed')
    inventories={}
    for key,label in [('conleche','con-leche'),('conagua','con-agua'),('kraken','kraken')]:
        path=C/f'evidence/native-staging-v1/{label}-source-inventory.json'
        inventories[key]=json.loads(path.read_text())
    workspaces=[]
    for wn in indexed.array(indexed.get(root,'workspaces')):
        key=indexed.field(wn,'workspace');roots=indexed.field(wn,'hypothetical_roots')
        producers=indexed.field(wn,'producers')
        contexts=indexed.field(wn,'source_contexts')
        recipes=indexed.field(wn,'recipes')
        artifact_hashes={row['parameter']['canonical_path']:i for i,row in enumerate(recipes['hash_nodes']) if row['op']=='selected_file_hash'}
        source_members={roots[pkg]+'/'+name:sha for pkg in roots for name,sha in inventories[pkg].items()}
        source_dirs=sorted({p for name in source_members for p in parents(name)})
        logs=[]
        if key=='conagua':
            for ident,p in producers.items():
                kind,owner,facet=p['job']
                if kind=='module' and facet=='ir' and owner[0]=='conagua' and owner[1][0] in ['ConAgua','ConAguaAsm']:
                    logs.append(dict(producer=ident,required_even_if_log_empty=True,
                        path_recipe=dict(prefix=roots['conagua']+'/_tmp/lake-cache-v2/logs/ConAgua/',
                            lowercase_16_digit_hex_expression=p['dependency_hash_expression'],suffix='.json'),
                        JSON_payload_recipe=dict(module='/'.join(owner[1])+'.lean',
                            log=dict(op='stable_filter',source='same_source_derived_nonsynthetic_module_trace.log',
                                     keep='row.level != "trace"',actual_value=None)),
                        warning_acceptance=False,actual_harvester_producer_authenticated=False))
        branches=[]
        for bn in indexed.array(indexed.get(wn,'branches')):
            hypothetical=indexed.field(bn,'hypothetical_LLVM_capability')
            records=indexed.field(bn,'artifact_rows')
            known={r['canonical_path'] for r in records}
            sides=[]
            for row in records:
                if row['kind']=='hash':
                    target=row['sidecar_target'];check_sidecar(target,known)
                    require(target in artifact_hashes,'sidecar byte variable missing')
                    sides.append(dict(path=row['canonical_path'],target=target,
                        payload_recipe=dict(encoding='ASCII',format='lowercase_exactly_16_hex_digits_no_newline',
                                            hash_expression=artifact_hashes[target])))
            dirs={p for name in known for p in parents(name)}
            if key=='conagua':dirs.update(parents(roots[key]+'/_tmp/lake-cache-v2/logs/ConAgua/PLACEHOLDER.json'))
            branches.append(dict(hypothetical_LLVM_capability=hypothetical,
                artifact_count=len(records),hash_sidecar_count=len(sides),hash_sidecar_recipes=sides,
                required_build_output_parent_directories=sorted(dirs),
                log_file_count_before_any_depHash_collision=len(logs),
                depHash_path_collision_policy='Distinct payload requirements must agree for a shared path; otherwise reject. No collision absence assumed.',
                concrete_runtime_membership=None))
        reserved=sorted({root+tail for root in roots.values() for tail in ['', '/.lake','/.lake/packages','/_tmp']})
        workspaces.append(dict(workspace=key,expected_tracked_source_members=source_members,
            source_parent_directories=source_dirs,reserved_source_model_directories=reserved,
            warning_store_recipes=logs,
            script_lock_recipe=None if key!='conagua' else dict(path=roots[key]+'/.lake/scripts-lake.lock',
                required_by_frozen_contract=True,bytes_hex='',size=0,actual_lock_operation=False),
            branches=branches,source_module_context_count=len(contexts['module_contexts']),
            producer_count=len(producers),source_nonlocal_header_names=indexed.field(wn,'nonlocal_literal_header_names'),
            full_installed_or_dynamic_closure=False,actual_Git_or_private_root_or_stage_membership=None))
    negative=0
    for bad,known in [('missing',{'present'}),('x.hash',{'x.hash'}),('x.trace',{'x.trace'}),(True,{True})]:
        try:check_sidecar(bad,known)
        except ValueError:negative+=1
        else:raise ValueError('malformed sidecar binding accepted')
    source=(C/'native_helper_setup_trace_semantics_v3.py').read_bytes()
    tree=ast.parse(source)
    cls=next(x for x in tree.body if isinstance(x,ast.ClassDef) and x.name=='Semantics')
    formulas={x.name:hashlib.sha256(ast.dump(x,include_attributes=False).encode()).hexdigest()
        for x in cls.body if isinstance(x,ast.FunctionDef) and x.name in ['derive_trace','derive_outputs','derive_setup','_import_info','_export','_transitive','_file_trace','_file_descriptor','_lean','_platform']}
    frontier={
        'Kraken_source_bytes':dict(retained_84_Lean_and_3_configs=True,current_fresh_stage_audit=None,
                                  current_Git_commit_probe=False,installed_or_native_Kraken_provider=None),
        'ToolFacts':dict(actual=None,required=['githash','version_core','target'],
            additional_observer_requirements=['stage0_false','primitive_LLVM_capability','two_actual_lanes','forty_raw_names','twenty_four_Env_vars','four_cache_absences']),
        'installed_modules':dict(actual_provider_map=None,source_nonlocal_vectors_are_direct_only=True,
            required='Root-first installed main/private/IR/companion and transitive resolution; complete current provider inventories, no earlier-root fallback or shadowing.'),
        'native_providers':dict(actual=None,required='Owned executable/ELF interpreter, needed-library/search/configuration inputs, symbols/versions/relocations and identified process-map evidence.'),
        'audit_E7':dict(exact_source=None,exact_imports=None,closure_complete=False,
            required='Separate finalized audit source and imports, full private proof-body/IR/provider closure if non-module mode, exact typed aliases/axioms and compiled-trust audit.'),
        'whole_filesystem_registry':dict(complete=False,missing=['accepted_fresh_stage_source_and_Git_membership','actual_private_roots','actual_tools_and_providers','new_control_and_receipt_membership','audit_command_outputs_and_evidence']),
        'dynamic_and_compiled_trust':dict(complete=False,required='Full relevant body/dynamic imports, unsafe/extern/implemented_by/computed_field/csimp, initializers and compiler-side evaluation reviewed separately.'),
        'harvester_and_wrapper':dict(actual_producer_authenticated=False,required='Bind the new selected CLI wrapper/harvester and warning policy to these source-derived requirements; no old successful default substitution.'),
    }
    require(hash_file(INDEX)['sha256']==INDEX_SHA,'index changed')
    OUT.mkdir(exist_ok=False)
    save(OUT/'auxiliary-recipes.json',dict(schema='native_explicit_auxiliary_output_recipes_v1',workspaces=workspaces,
        formula_source_sha256=hashlib.sha256(source).hexdigest(),formula_AST_sha256=formulas,
        artifact_contract_source_sha256=hash_file(C/'native_helper_artifact_contract_v2.py')['sha256'],
        negative_sidecar_binding_cases=negative,actual_membership_validated=False,
        runtime_acceptance=False,proof_acceptance=False,full_port_complete=False))
    save(OUT/'unresolved-frontier.json',dict(schema='native_explicit_projection_unresolved_frontier_v1',obligations=frontier,
        old_D_satisfied=False,old_D_modified=False,failed_default_reclassified=False,
        current_runtime_ToolFacts_or_provider_or_capability_invented=False,
        runtime_acceptance=False,proof_acceptance=False,full_port_complete=False))
    save(OUT/'input-pins.json',retained)
    summary=dict(source_module_contexts={w['workspace']:w['source_module_context_count'] for w in workspaces},
        producer_counts={w['workspace']:w['producer_count'] for w in workspaces},
        warning_recipe_count={w['workspace']:len(w['warning_store_recipes']) for w in workspaces},
        sidecar_counts={w['workspace']:[b['hash_sidecar_count'] for b in w['branches']] for w in workspaces},
        tracked_source_membership_recipes={w['workspace']:len(w['expected_tracked_source_members']) for w in workspaces},
        all_3316_retained_inputs_rehashed=True)
    save(OUT/'summary.json',summary)
    print(json.dumps(summary,indent=2))

if __name__=='__main__':run()
