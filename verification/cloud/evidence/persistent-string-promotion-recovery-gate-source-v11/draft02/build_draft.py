"""Additive draft02 source generation only; no proof, process or runtime readers."""
from pathlib import Path
import ast,hashlib,json
H=Path(__file__).resolve().parent;P=H.parent/'draft01';C=H.parents[2]
def raw(p,h=None):
 b=p.read_bytes();assert h is None or hashlib.sha256(b).hexdigest()==h;return b.decode()
def save(n,s):
 with (H/n).open('x')as f:f.write(s)
def part(s,n):
 hits=[x for x in ast.parse(s).body if isinstance(x,(ast.FunctionDef,ast.ClassDef))and x.name==n];assert len(hits)==1
 return ast.get_source_segment(s,hits[0])
def replace_part(s,n,new):
 old=part(s,n);assert s.count(old)==1;return s.replace(old,new)
def assign_part(s,n):
 hits=[x for x in ast.parse(s).body if isinstance(x,ast.Assign)and len(x.targets)==1 and isinstance(x.targets[0],ast.Name)and x.targets[0].id==n];assert len(hits)==1
 return ast.get_source_segment(s,hits[0])
def assign(s,n,value):
 old=assign_part(s,n);assert s.count(old)==1;return s.replace(old,n+' = '+repr(value))
def defs(s):
 nodes=[n for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))]
 assert len(nodes)==len({n.name for n in nodes}),'duplicate definition'
 return {n.name:ast.dump(n,include_attributes=False)for n in nodes}
oldm=raw(C/'evidence/persistent-string-promotion-recovery-gate-source-v10/source_migration.py','54e6e9cfcd1ad403185e9bf238d5f5e919f1e5712b513945e311672dce9aecd5')
oldh=raw(C/'evidence/persistent-string-promotion-recovery-gate-source-v10/recovery_operational_v10.py','424a4e0f78b1c93a16caa74087af226ab4819a2df175763dfd1c9c3ff2ff3685')
m=raw(P/'source_migration_v11.draft.py','695499401750145e313ac7b67ac21151e3259fa422468cdb0b9b67b5ec682d72')
for name in ('v11_require_activation','v11_pool_provenance','v11_verify_current_recipe'):
 m=replace_part(m,name,'')
m=assign(m,'V11_STATUS','SOURCE_CANDIDATE')
assert m.count('V11_ACTUAL_ANCHORS')==2;m=m.replace('V11_ACTUAL_ANCHORS','V11_INERT_V6_ANCHORS')
route={'command_template':{'path':str(C/'evidence/persistent-string-promotion-generation5-preservation-root-source-v1/command-template.json'),'sha256':'543c9a437030a82c007e54e06e988daabde2d621a59e7d9ebd0507cf6a09e8c8'},
 'source_root_review':{'path':str(C/'persistent-string-promotion-generation5-preservation-root-source-review-v1.json'),'sha256':'49302f723a68e89f03e2b109e1a2deafab8894fd9dbed9a5437adac1632fb5c5'},
 'source_peer_review':{'path':str(C/'persistent-string-promotion-generation5-preservation-independent-source-review-v1.json'),'sha256':'d532badfee131b3280bd8dbdd79f2932f439c3c0ac375bb3b35bac9761e0b5ee'}}
m=assign(m,'V11_GENERATION5_ROUTE',route)
current=part(oldm,'v10_current_plan').replace('def v10_current_plan(', 'def v11_current_plan(').replace('persistent_string_promotion_v5_recovery_source_plan_v1','persistent_string_promotion_v6_recovery_source_plan_v1').replace('V10 ','V11 ').replace('fixed V5','fixed V6')
core=part(m,'_v11_verify_current_recipe');before="""    current=dict(prior)
    current.update(recipe=recovery['current_recipe'],concrete_recipe=recipe['concrete_recipe'],command_argv=recipe['command_argv'],
        expected_request_sha256=recipe['expected_request']['sha256'],build=destinations['build'],outer_log=destinations['log'],outer_evidence=destinations['outer_evidence'])"""
assert core.count(before)==1;core=core.replace(before,"    current=v11_current_plan(prior,recovery,recipe)")
m=replace_part(m,'_v11_verify_current_recipe',core)
m+='\n\n'+current+'\n\n'+raw(H/'static_provenance.py')+'\n'
assert m.startswith(oldm) and all(defs(m)[k]==v for k,v in defs(oldm).items())
save('source_migration_v11.draft.py',m)
h=raw(P/'recovery_operational_v11.draft.py','c2d018e89fbf7bb29f4e1789ad5ab3cfaf8a2aadf59c1349a6b8c51179721d42')
h=assign(h,'V11_HELPER_STATUS','SOURCE_CANDIDATE')
static=raw(H/'static_provenance.py');binding_node=next(n for n in ast.parse(static).body if isinstance(n,ast.Assign)and n.targets[0].id=='V11_STATIC_PROVENANCE');bindings=ast.literal_eval(binding_node.value)
h=assign(h,'V11_HISTORY_ACTUAL_BINDINGS',bindings).replace('V11_HISTORY_ACTUAL_BINDINGS','V11_HISTORY_STATIC_BINDINGS')
activation="""def v11_history_require_activation():
    need(V11_HELPER_STATUS=='SOURCE_CANDIDATE' and
         set(V11_HISTORY_STATIC_BINDINGS)=={'canonical_promotion','v5_root_preservation_disposition',
          'v5_independent_preservation_review','v5_whole_generation_manifest','v5_preservation_collection',
          'v5_root_actual_review','v5_source_root_review','v5_source_peer_review'} and
         all(value is not None for value in V11_HISTORY_STATIC_BINDINGS.values()),
         'HELD V11 helper: exact static preservation/promotion bindings unresolved')
    for value in V11_HISTORY_STATIC_BINDINGS.values():ref(value)"""
h=replace_part(h,'v11_history_require_activation',activation)
h=replace_part(h,'v11_generation5_collected_pair','')
later=part(h,'later_history');before="""        if v10_full_collection_job(job):
            collection,outcome=v10_collected_pair(inputs,job,legacy,history)""";after="""        if v11_generation5_job(job):
            collection,outcome=v11_generation5_collected_pair(inputs,job,legacy,history)
        elif v10_full_collection_job(job):
            collection,outcome=v10_collected_pair(inputs,job,legacy,history)"""
assert later.count(before)==1;later=later.replace(before,after);h=replace_part(h,'later_history',later)
later=part(h,'later_history');before="        control=later_control_pids(start,outcome,job['control_pids'],earliest,ended,legacy)"
after=before+"\n        if type(job['session_id'])is int and job['session_id']==73700:\n            need(same(sorted(control),v11_failed_job_controls(inputs,job,legacy)),'complete exact failed V5 control union')"
assert later.count(before)==1;later=later.replace(before,after);h=replace_part(h,'later_history',later)
h+='\n\n'+raw(H/'failed_job_controls.py')+'\n\n'+raw(H/'generation5_route.py')+'\n'
changed=[k for k,v in defs(oldh).items()if defs(h).get(k)!=v]
assert changed==['v10_historical_checked_map','later_history','validate'],changed
save('recovery_operational_v11.draft.py',h)
report={'schema':'promotion_v11_draft02_source_conservation_v1','source_generation_only':True,
 'unchanged_v10_migration_prefix_sha256':hashlib.sha256(oldm.encode()).hexdigest(),
 'unchanged_v10_migration_definitions':sorted(defs(oldm)),
 'helper_changed_from_v10':changed,'helper_unchanged_from_v10':[k for k in defs(oldh)if k not in changed],
 'helper_added':sorted(set(defs(h))-set(defs(oldh))),
 'new_static_binding_keys':sorted(bindings),'unresolved_static_binding_keys':sorted(k for k,v in bindings.items()if v is None),
 'runtime_gate_absence_boundary_pinned_in_source':False,'immutable_v6_null_anchor_count':11,
 'production_guard_outer_materializer_generated':False,'physical_boundary_prepared':False,
 'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save('conservation.json',json.dumps(report,sort_keys=True,indent=2)+'\n')
print(json.dumps({'migration_sha256':hashlib.sha256(m.encode()).hexdigest(),'helper_sha256':hashlib.sha256(h.encode()).hexdigest(),
 'helper_changed_from_v10':changed,'unresolved_static_bindings':report['unresolved_static_binding_keys'],'full_port_complete':False},sort_keys=True))
