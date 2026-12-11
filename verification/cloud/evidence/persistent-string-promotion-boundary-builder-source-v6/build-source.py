"""Generate inert V6 materializer source from exact V5; no preparation or payload reads."""
import ast,hashlib,json,re,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=Path(__file__).parent
S=E/'persistent-string-promotion-boundary-builder-source-v5/materialize_boundary.py'
NEW=E/'persistent-string-promotion-recovery-gate-source-v11';checked={}
def read(p,h):
 b=Path(p).read_bytes();assert hashlib.sha256(b).hexdigest()==h,(str(p),h);checked[str(p)]=h;return b
assert len(sys.argv)==4 and all(re.fullmatch('[0-9a-f]{64}',h)for h in sys.argv[1:])
plan_sha,guard_sha,outer_sha=sys.argv[1:]
old=read(S,'43efb916bc0ecc66a704a8bf9ad2314df7a9eb0a8577308126f287f6c0e87037').decode()
tree=ast.parse(old);assign=next(n for n in tree.body if isinstance(n,ast.Assign)and n.targets[0].id=='SOURCES');sources=ast.literal_eval(assign.value)
updated={
 'plan':(str(C/'persistent-string-promotion-launcher-candidate-v11.json'),plan_sha),
 'guard':(str(E/'run-persistent-string-promotion-guard-v11.py'),guard_sha),
 'outer':(str(E/'launch-persistent-string-promotion-actual-v11.py'),outer_sha),
 'helper':(str(NEW/'recovery_operational_v11.py'),'df8bb6ce5aeab71a49c9ce675f7655a7e1bf6d791cb016cecddc7298585d56b1'),
 'source_migration':(str(NEW/'source_migration.py'),'acd8f18fc7a561196bc0b4eec6b6198732d0200230f62afc998695c94ff7417f'),
 'source_root':(str(C/'persistent-string-promotion-recovery-root-source-review-v11.json'),None),
 'source_peer':(str(C/'persistent-string-promotion-recovery-independent-source-review-v11.json'),None),
}
for key,(p,h)in updated.items():
 if h is not None:read(p,h)
plan=json.loads(read(*updated['plan']));assert plan['schema']=='persistent_string_promotion_recovery_source_plan_v11'
assert len(plan['actual_anchors'])==18 and all(v is None for v in plan['actual_anchors'].values())
sources.update(updated)
new=old.replace(ast.get_source_segment(old,assign),'SOURCES = '+repr(sources),1)
changes={
 "OUTPUT = E+'/persistent-string-promotion-boundary-bindings-v5'":"OUTPUT = E+'/persistent-string-promotion-boundary-bindings-v6'",
 "'exact V10 embedded migration source differs'":"'exact V11 embedded migration source differs'",
 "'<pinned V10 historical/current source migration>'":"'<pinned V11 historical/current source migration>'",
 'def source_closure(memory,plan,guard,provenance):':'def source_closure(memory,plan,guard,loop_provenance,pool_provenance):',
 "root['schema']=='persistent_string_promotion_recovery_root_source_review_v10'":"root['schema']=='persistent_string_promotion_recovery_root_source_review_v11'",
 " guard['v7_bind_base_source_closure'](guard['V10HistoricalSourceView'](memory,'bound',provenance))":" # Only the original V7 base closure uses both historical old-source views.\n guard['v7_bind_base_source_closure'](guard['V10HistoricalSourceView'](\n     guard['V11PoolHistoricalSourceView'](memory,'bound',pool_provenance),'bound',loop_provenance))",
 'def prepare(binding,buffers):\n':'def prepare(binding,buffers):\n # The inert source must reject before constructing Memory until both review pins are finalized.\n for key in (\'source_root\',\'source_peer\'):descriptor(ref(key))\n',
 "plan['schema']=='persistent_string_promotion_recovery_source_plan_v10'":"plan['schema']=='persistent_string_promotion_recovery_source_plan_v11'",
 " provenance=legacy['v10_provenance'](memory,{'jobs':binding['post_disposition_jobs']})\n root=source_closure(memory,plan,guard,provenance)":" loop_provenance=legacy['v10_provenance'](memory,{'jobs':binding['post_disposition_jobs']})\n pool_provenance=legacy['v11_pool_provenance'](memory,{'jobs':binding['post_disposition_jobs']})\n root=source_closure(memory,plan,guard,loop_provenance,pool_provenance)",
 " base,_=legacy['v10_verify_current_recipe'](snapshot,plan,base,provenance)":" base,_=legacy['v11_verify_current_recipe'](snapshot,plan,base,loop_provenance,pool_provenance)",
}
for a,b in changes.items():
 assert new.count(a)==1,(a,new.count(a));new=new.replace(a,b)
ot,nt=ast.parse(old),ast.parse(new)
def definitions(s,t):return {n.name:ast.get_source_segment(s,n)for n in t.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
od,nd=definitions(old,ot),definitions(new,nt)
changed=sorted(k for k in od if od[k]!=nd[k]);assert set(od)==set(nd) and changed==['prepare','retained_pure_functions','source_closure']
assert all(nd[k]==od[k]for k in ('Memory','RetainedSnapshot','prepared_snapshot','materialize','runner_policy','archive_bytes'))
assert new.count("history_ref=memory.add_history(history)")==old.count("history_ref=memory.add_history(history)")==1
assert "'recorded_utc':binding['recorded_utc']" in nd['prepare']
mig=read(*updated['source_migration']).decode();oldmig=read(E/'persistent-string-promotion-recovery-gate-source-v10/source_migration.py','54e6e9cfcd1ad403185e9bf238d5f5e919f1e5712b513945e311672dce9aecd5').decode();assert mig.startswith(oldmig)
names={n.name for n in ast.parse(mig).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))};consts={n.targets[0].id for n in ast.parse(mig).body if isinstance(n,ast.Assign)}
mn=[n for n in ast.parse(mig).body if isinstance(n,(ast.Assign,ast.FunctionDef,ast.ClassDef))]
for key in ('guard','outer'):
 raw=read(*updated[key]);selected=[n for n in ast.parse(raw).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name in names or isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in consts]
 assert [ast.dump(n,include_attributes=False)for n in selected]==[ast.dump(n,include_attributes=False)for n in mn]
out=H/'materialize_boundary.draft.py'
with out.open('x')as f:f.write(new)
report={'schema':'promotion_boundary_materializer_v6_source_conservation_v1','baseline':{'path':str(S),'sha256':checked[str(S)]},'candidate':{'path':str(out),'sha256':hashlib.sha256(new.encode()).hexdigest()},'checked_source_files':checked,'changed_functions':changed,'unchanged_definitions':sorted(set(od)-set(changed)),'changed_assignments':['OUTPUT','SOURCES'],'changed_source_descriptors':sorted(updated),'exact_replacements':changes,'review_descriptors_remaining_null':['source_root','source_peer'],'source_review_finalization':'Only two None SHA literals in SOURCES may be replaced with exact independently/root-reviewed V11 source review digests. No change to any function or other assignment.','history_materialization':'Existing binding recorded_utc and OUTPUT/post-disposition-history.json construction unchanged except OUTPUT=v6; root-issued historical support descriptor is not reused as generated history.','all_31_definition_names_conserved':True,'all_28_other_definitions_byte_identical':True,'full_shared_migration_AST_equal_in_guard_outer_and_standalone':True,'original_V10_migration_prefix_byte_identical':True,'runtime_prepare_performed':False,'actual_gate_issued':False,'compiler_launch_authorized':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(H/'conservation.json').open('x')as f:json.dump(report,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'candidate':report['candidate'],'changed_functions':changed,'unchanged_definitions':len(report['unchanged_definitions']),'review_pins_null':True,'full_port_complete':False}))
