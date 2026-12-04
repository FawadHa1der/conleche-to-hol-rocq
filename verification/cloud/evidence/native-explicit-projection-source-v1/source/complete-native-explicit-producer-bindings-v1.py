"""Explicit source/context/reason bindings for every symbolic output producer.

The raw recipe carrier's context field is module-only: executable rows carry
null there. This companion supplies their exact synthetic root contexts too.
It is normative for effective artifact contexts and never changes raw evidence.
"""
from pathlib import Path
import hashlib
import json

C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
OUT=C/'evidence/native-explicit-projection-source-v1'

def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()

helper=C/'evidence/finalize-native-explicit-projection-source-v1.py'
env={'__name__':'retained_index_query_helper'}
exec(compile(helper.read_bytes(),str(helper),'exec'),env)
Indexed=env['Indexed'];require=env['require'];save=env['save']
frontpath=C/'evidence/native-explicit-projection-indexed-v1/frontier.indexed.json'
projpath=C/'evidence/native-explicit-projection-indexed-v1/projection.indexed.json'
require(sha(frontpath)=='217eec10549b8dc9dec79cb11736cfd3d94fc0bcb2f62cde17fde691ca316c39','frontier index')
require(sha(projpath)=='575c51b7a9c53587935a70bf1da56fe0d3ca65f3740ea2b6b010af050081ce1d','projection index')
front=Indexed(frontpath);proj=Indexed(projpath)

def describe(job):
    kind,key,facet=job
    return kind+':'+key[0]+':'+('.'.join(key[1]) if type(key[1]) is list else key[1])+':'+facet

frontws={front.field(n,'workspace'):n for n in front.array(front.get(front.index['root'],'workspaces'))}
bindings={};counts={}
source_code_pins={name:sha(C/name) for name in ['native_helper_artifact_contract_v2.py',
    'native_helper_context_resolution_v1.py','native_helper_semantics_core_v2.py',
    'native_helper_setup_trace_semantics_v3.py','native_explicit_symbolic_recipes_v1.py']}
for wn in proj.array(proj.get(proj.index['root'],'workspaces')):
    workspace=proj.field(wn,'workspace');fn=frontws[workspace]
    resolution=proj.field(wn,'source_contexts')
    contexts={tuple(r['key']):r for r in resolution['module_contexts']}
    originalbranches=front.array(front.get(fn,'hypothetical_registries'))
    reasons={describe(r['job']):r['reasons'] for r in front.field(originalbranches[0],'reasons')}
    producers=proj.field(wn,'producers');rows={};executables=0
    for ident,row in producers.items():
        kind,key,facet=row['job']
        if kind=='module':
            module_key=(key[0],'.'.join(key[1]))
            context=contexts[module_key]['context']
            require(row['context']==context,'explicit module context differs')
        else:
            require(kind=='executable' and row['family']=='executable' and row['context'] is None,'raw non-module context carrier')
            require(row['ordered_source_dependencies'] and row['ordered_source_dependencies'][0]['index']==0,'executable root-first input')
            module_key=tuple(row['ordered_source_dependencies'][0]['key'])
            context=contexts[module_key]['context']
            require(context==['executable',key[0],key[1]],'exact executable synthetic root context')
            executables+=1
        source=contexts[module_key]
        rows[ident]=dict(job=row['job'],effective_context=context,source_module_key=list(module_key),
            source_relative=source['source'],source_sha256=source['sha256'],
            all_facet_reachability_reasons=reasons[ident],ordered_dependency_recipe=ident,
            input_tree_recipe_root=row['trace_root'],dependency_hash_expression=row['dependency_hash_expression'],
            source_code_pins_reference='source_code_pins',actual_source_or_context_observation=False)
    artifacts_checked=0
    for bn in proj.array(proj.get(wn,'branches')):
        for artifact in proj.field(bn,'artifact_rows'):
            binding=rows[artifact['producer']]
            require(artifact['job']==binding['job'],'artifact producer job')
            require(artifact['context'] is None or artifact['context']==binding['effective_context'],'artifact module-only context disagrees')
            artifacts_checked+=1
    bindings[workspace]=rows
    counts[workspace]=dict(producers=len(rows),executable_synthetic_contexts=executables,artifact_rows_bound=artifacts_checked)
save(OUT/'producer-bindings.json',dict(schema='native_explicit_complete_producer_bindings_v1',workspaces=bindings,
    effective_artifact_context_rule='For every artifact row r, use workspaces[workspace][r.producer].effective_context. The raw context slot is module-only and null for executable producers; it is not an unresolved effective context.',
    source_code_pins=source_code_pins,counts=counts,
    input_pins={'frontier_index':sha(frontpath),'projection_index':sha(projpath),'query_helper':sha(helper)},
    actual_context_or_runtime_validation=False,proof_acceptance=False,runtime_acceptance=False,full_port_complete=False))
print(json.dumps(counts,indent=2))
