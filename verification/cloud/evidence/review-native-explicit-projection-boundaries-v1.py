"""Finite source-only negative cases for the symbolic/runtime boundary."""
from pathlib import Path
base=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/review-native-explicit-projection-source-v1.py')
__name__='independent_fixture_library'
exec(compile(base.read_bytes(),str(base),'exec'),globals())
sources={name:bind(C/(name+'.py'),retain=True)for name in ['native_helper_artifact_contract_v2','native_helper_context_resolution_v1','native_helper_semantics_core_v2','native_helper_setup_trace_semantics_v3','native_explicit_symbolic_recipes_v1']}
candidate=read(C/'native-explicit-target-projection-source-v1.json','f4da4bd1bf1034304474fbc0c7821b2ea0b673a7b185595e369c2f021c5f7bc2')
for n,b in sources.items():require(hashlib.sha256(b).hexdigest()==candidate['references'][n+'.py']['sha256'],'model pin')
cases=[]
def good(n,f):f();cases.append({'case':n,'passed':True})
def bad(n,f):
    try:f()
    except ValueError:cases.append({'case':n,'refused':True});return
    raise ValueError('negative accepted '+n)
with pure():
    modules={n:load(n,b)for n,b in sources.items()}
    core=modules['native_helper_semantics_core_v2'];sem=modules['native_helper_setup_trace_semantics_v3'];sym=modules['native_explicit_symbolic_recipes_v1']
    # These are source buffers for a finite fixture, never actual artifact bytes.
    raw=b'module\nprelude\n';cfg=b'name = "fixture"\n[[lean_lib]]\nname = "Fixture"\n'
    data={'fixture':{'root':'SOURCE/fixture','config':cfg,'inventory':{'lakefile.toml':hashlib.sha256(cfg).hexdigest(),'Fixture.lean':hashlib.sha256(raw).hexdigest()},'sources':{'Fixture.lean':raw}}}
    targets=[('fixture','module','Fixture')];roots={'fixture':'/HYPOTHETICAL/fixture'};key=('fixture',('Fixture',))
    pool=sym.Pool('fixture')
    with sym.lift(core,sem,pool)as Lifted:
        model=Lifted('4.35.0',data,targets,roots)
        bad('actual_owned_byte_read_forbidden',lambda:model._bytes('/HYPOTHETICAL/fixture'))
        bad('actual_setup_validation_forbidden',lambda:model.check_setup(key,b'{}'))
        bad('actual_trace_validation_forbidden',lambda:model.check_trace('module',key,b'{}'))
        bad('unresolved_capability_output_refused',lambda:model.derive_outputs('module',key))
        bad('symbolic_tree_runtime_serialization_refused',lambda:model.derive_trace('module',key).serialized_inputs())
        bad('nonhypothetical_descriptor_refused',lambda:model._file_descriptor('/actual/unsupported','o'))
        path=model.artifact_path(key,'olean');trace=model._file_trace(key,'olean');desc=model._file_descriptor(path,'olean')
        good('artifact_trace_descriptor_share_one_unknown',lambda:require(trace.hash.index==desc['hash_expression'] and pool.hash_nodes[trace.hash.index]['actual_hash']is None and pool.hash_nodes[trace.hash.index]['actual_bytes']is None,'parameter identity'))
        good('opaque_getters_remain_symbolic',lambda:require(all(pool.hash_nodes[t.hash.index]['actual_value']is None for t in (model._lean(),model._platform())),'unresolved getters'))
        bad('incomplete_capability_map_refused',lambda:Lifted('4.35.0',data,targets,roots,capabilities={}))
        bad('nonprimitive_capability_map_refused',lambda:Lifted('4.35.0',data,targets,roots,capabilities={'fixture':1}))
        bad('untyped_ToolFacts_refused',lambda:Lifted('4.35.0',data,targets,roots,tool_facts={}))
        shapes=[]
        for capability in (False,True):
            explicit=Lifted('4.35.0',data,targets,roots,capabilities={'fixture':capability});shape=explicit.derive_outputs('module',key);shapes.append(shape)
        good('hypothetical_capability_changes_only_bc_shape',lambda:require(set(shapes[1])-set(shapes[0])=={'b'} and {k:v for k,v in shapes[1].items()if k!='b'}==shapes[0],'two output shape alternatives'))
    bad('unknown_getter_field_refused',lambda:pool.tool_string('version_core'))
    for value in (True,-1,2**64):bad('non_UInt64_'+str(value),lambda v=value:pool.constant(v))
    # A reached unsupported precompile declaration stays a blocker.
    changed=copy.deepcopy(data);newcfg=cfg+b'precompileModules = true\n';changed['fixture']['config']=newcfg;changed['fixture']['inventory']['lakefile.toml']=hashlib.sha256(newcfg).hexdigest()
    bad('reached_precompile_not_weakened',lambda:sem.Semantics('4.35.0',changed,targets,roots))
    require(not DENIED,'source-only execution boundary')
save('boundary-fixtures.json',{'schema':'native_explicit_independent_boundary_fixtures_v1','cases':cases,'positive':sum('passed'in r for r in cases),'negative':sum('refused'in r for r in cases),'forbidden_calls':DENIED,'actual_artifact_or_ToolFacts_fixture':False,'runtime_acceptance':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'positive':sum('passed'in r for r in cases),'negative':sum('refused'in r for r in cases)}))
