"""Additional exact labels, synthetic contexts, limits, and final input check."""
from pathlib import Path
base=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/review-native-explicit-projection-source-v1.py')
__name__='independent_structure_library'
exec(compile(base.read_bytes(),str(base),'exec'),globals())
before=read(OUT/'input-pins-after-formulas.json');candidate,inputs=pin_candidate()
aux=read(PACK/'auxiliary-recipes.json');bindings=read(PACK/'producer-bindings.json');unresolved=read(PACK/'unresolved-frontier.json')
for flag in ('native_execution_authorized','new_runtime_worker_stager_observer_or_completed_auditor_implemented','runtime_acceptance','proof_acceptance','full_port_complete','old_D_modified','old_D_satisfied','failed_default_reclassified','compiler_ABI_ISA_correspondence','installed_dynamic_or_audit_closure_complete','actual_complete_filesystem_registry'):
    require(candidate[flag]is False,'source-only candidate boundary '+flag)
for flag in ('actual_ToolFacts','actual_capabilities','actual_installed_or_native_provider_map','actual_stage_or_build_or_freshness_or_theorem_receipts'):require(candidate[flag]is None,'runtime fact absent')
formula_source=bind(C/'native_helper_setup_trace_semantics_v3.py',retain=True)
cls=next(n for n in ast.parse(formula_source).body if isinstance(n,ast.ClassDef)and n.name=='Semantics')
actual={n.name:hashlib.sha256(ast.dump(n,include_attributes=False).encode()).hexdigest()for n in cls.body if isinstance(n,ast.FunctionDef)and n.name in aux['formula_AST_sha256']}
require(actual==aux['formula_AST_sha256'],'complete published formula AST pin set')
require(aux['formula_source_sha256']==hashlib.sha256(formula_source).hexdigest(),'formula source pin')
workspace_rows=[]
for label in ('frontier','projection'):
    p=C/f'evidence/native-explicit-projection-indexed-v1/{label}.indexed.json';dag=DAG(read(p));del BUFFERS[str(p)];gc.collect()
    for n in dag.array(dag.get(dag.root,'workspaces')):
        workspace=dag.field(n,'workspace');roots={'conleche':'/HYPOTHETICAL/con-leche'}if workspace=='conleche'else{'conagua':'/HYPOTHETICAL/con-agua','kraken':'/HYPOTHETICAL/con-agua/.lake/packages/Kraken'}
        require(roots==dag.field(n,'hypothetical_roots'),'independently selected hypothetical paths')
        resolution=dag.field(n,'source_contexts');counts=collections.Counter(r['key'][1].split('.')[0]for r in resolution['module_contexts'])
        require(sum(counts.values())==(560 if workspace=='conleche'else 933),'context total')
        if workspace=='conagua':require(dict(counts)=={'ConAgua':315,'ConLeche':536,'ConRon':65,'Kraken':17},'nightly namespace frontier')
        ns=resolution['nonlocal_import_names'];require(len(ns)==(16 if workspace=='conleche'else 38),'nonlocal source names')
        bs=dag.array(dag.get(n,'hypothetical_registries'if label=='frontier'else'branches'))
        require(len(bs)==2,'exact two branches')
        for expected,b in zip((False,True),bs):
            value=dag.field(b,'hypothetical_LLVM_capability');require(type(value)is bool and value is expected,'ordered primitive hypothetical labels')
            require(dag.field(b,'actual_capability_observation')is None,'unobserved capability')
        if label=='projection':
            recipes=dag.field(n,'recipes');require(recipes['actual_ToolFacts']is None and recipes['actual_artifact_bytes']is None and recipes['runtime_acceptance']is False and recipes['proof_acceptance']is False and recipes['full_port_complete']is False,'DAG no actual facts or acceptance')
            exes=[r for r in bindings['workspaces'][workspace].values()if r['job'][0]=='executable'];require(len(exes)==(0 if workspace=='conleche'else 4),'all executable contexts')
            for row in exes:require(row['effective_context']==['executable',row['job'][1][0],row['job'][1][1]],'synthetic executable context exact')
            workspace_rows.append({'workspace':workspace,'namespace_context_counts':dict(counts),'synthetic_executable_contexts':[r['effective_context']for r in exes]})
        dag.cache.clear()
    del dag;gc.collect()
for w in aux['workspaces']:
    is_nightly=w['workspace']=='conagua';expected=None if not is_nightly else {'path':'/HYPOTHETICAL/con-agua/.lake/scripts-lake.lock','required_by_frozen_contract':True,'bytes_hex':'','size':0,'actual_lock_operation':False}
    require(w['script_lock_recipe']==expected,'zero-byte script lock is recipe only')
    for capability,b in zip((False,True),w['branches']):
        require(type(b['hypothetical_LLVM_capability'])is bool and b['hypothetical_LLVM_capability']is capability,'auxiliary branch label')
        require(b['log_file_count_before_any_depHash_collision']==(315 if is_nightly else 0),'log count without collision assumption')
        require(b['depHash_path_collision_policy']=='Distinct payload requirements must agree for a shared path; otherwise reject. No collision absence assumed.','collision refusal retained')
        require(b['concrete_runtime_membership']is None,'no actual membership')
    require(w['full_installed_or_dynamic_closure']is False and w['actual_Git_or_private_root_or_stage_membership']is None,'frontier remains open')
require(unresolved['obligations']['audit_E7']['exact_source']is None and unresolved['obligations']['audit_E7']['exact_imports']is None and unresolved['obligations']['audit_E7']['closure_complete']is False,'E7 not closed')
negative=0
for raw in (b'{"x":1,"x":2}',b'{"x":NaN}',b'{"x":Infinity}'):
    try:strict(raw)
    except ValueError:negative+=1
    else:raise ValueError('invalid strict JSON accepted')
for name,row in before.items():bind(name,row['sha256'],row['bytes'],old=row)
save('structural-crosschecks.json',{'schema':'native_explicit_independent_structural_crosschecks_v1','workspaces':workspace_rows,'formula_AST_pins_checked':len(actual),'additional_JSON_negative_fixtures':negative,'before_after_unchanged_inputs':len(before),'hypothetical_branches_and_roots_exact':True,'source_only_limits_checked':True,'runtime_acceptance':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'structural_crosschecks':'passed','unchanged_inputs':len(before),'additional_negative_fixtures':negative}))
