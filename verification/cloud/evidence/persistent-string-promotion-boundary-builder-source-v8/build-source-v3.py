"""Derive inert MAT8 from frozen MAT7; source-only, no preparation or payload reads."""
import ast,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=Path(__file__).parent;V=E/'persistent-string-promotion-recovery-gate-source-v13';checked={}
def digest(b):return hashlib.sha256(b).hexdigest()
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.suffix in ('.py','.json','.md','.txt')
 assert p.resolve(strict=True)==p and p.stat().st_size<=32*2**20
 b=p.read_bytes();s=digest(b);assert h is None or h==s,(str(p),s,h);checked[str(p)]=s;return b
def encode(v):return (json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def change(s,a,b,n=1):assert s.count(a)==n,(a,s.count(a),n);return s.replace(a,b)
def parts(s):return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
oldpath=E/'persistent-string-promotion-boundary-builder-source-v7/materialize_boundary.py'
old=read(oldpath,'428479310665bb196248277517a1f689094603b645132fd2056188c3db226f2d').decode()
generation=json.loads(read(V/'integration-represented-v1/source-generation.json'))
updated={key:(generation[field]['path'],generation[field]['sha256'])for key,field in [('plan','plan'),('guard','guard'),('outer','outer'),('helper','helper'),('source_migration','migration')]}
updated.update(source_root=(str(C/'persistent-string-promotion-recovery-root-source-review-v13.json'),None),source_peer=(str(C/'persistent-string-promotion-recovery-independent-source-review-v13.json'),None))
context_path=E/'persistent-string-promotion-boundary-prepared-context-source-v1/prepared_context_v2.py'
context=read(context_path,'6645730c9a5a6d80e4a24825b463402ebb3782eda82f3b37fd275e87fbe17dca').decode()
updated.update(prepared_context=(str(context_path),'6645730c9a5a6d80e4a24825b463402ebb3782eda82f3b37fd275e87fbe17dca'),prepared_context_root=(str(C/'persistent-string-promotion-boundary-prepared-context-root-source-review-v2.json'),'0363f08e579b91f3fed0f6f83e6e951363bd88f7b12d3ece3f13d4dfc46a01dc'),prepared_context_peer=(str(E/'persistent-string-promotion-v13-phase-buffer-budget-independent-v1/prepared-context-review-v2.json'),'b6ca2c795bf06d55a0d4b8fe9dd68fc5fba3a862454bf82fa4106b3417897f59'))
for p,h in updated.values():
 if h is not None:read(p,h)
plan=json.loads(read(*updated['plan']));assert plan['schema']=='persistent_string_promotion_recovery_source_plan_v13'
assert len(plan['actual_anchors'])==18 and all(v is None for v in plan['actual_anchors'].values())
tree=ast.parse(old);node=next(n for n in tree.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='SOURCES');sources=ast.literal_eval(node.value);sources.update(updated)
new=change(old,ast.get_source_segment(old,node),'SOURCES = '+repr(sources))
changes={
 "OUTPUT = E+'/persistent-string-promotion-boundary-bindings-v7'":"OUTPUT = E+'/persistent-string-promotion-boundary-bindings-v10'",
 "'exact V12 embedded migration source differs'":"'exact V13 embedded migration source differs'",
 "'<pinned V12 historical/current source migration>'":"'<pinned V13 historical/current source migration>'",
 'def source_closure(memory,plan,guard,loop_provenance,pool_provenance,new_pool_provenance):':'def source_closure(memory,plan,guard,loop_provenance,pool_provenance,new_pool_provenance,preparation_provenance):',
 "root['schema']=='persistent_string_promotion_recovery_root_source_review_v12'":"root['schema']=='persistent_string_promotion_recovery_root_source_review_v13'",
 "guard['V12PoolHistoricalSourceView'](memory,'bound',new_pool_provenance)":"guard['V12PoolHistoricalSourceView'](guard['V13PreparationHistoricalSourceView'](memory,'bound',preparation_provenance),'bound',new_pool_provenance)",
 "plan['schema']=='persistent_string_promotion_recovery_source_plan_v12'":"plan['schema']=='persistent_string_promotion_recovery_source_plan_v13'",
 " root=source_closure(memory,plan,guard,loop_provenance,pool_provenance,new_pool_provenance)":" preparation_provenance=legacy['v13_preparation_provenance'](memory,{'jobs':binding['post_disposition_jobs']})\n root=source_closure(memory,plan,guard,loop_provenance,pool_provenance,new_pool_provenance,preparation_provenance)",
 " base,_=legacy['v12_verify_current_recipe'](snapshot,plan,base,loop_provenance,pool_provenance,new_pool_provenance)":" base,_=legacy['v13_verify_current_recipe'](snapshot,plan,base,loop_provenance,pool_provenance,new_pool_provenance,preparation_provenance)",
 " history={'schema':'persistent_string_promotion_post_disposition_history_v12'":" history={'schema':'persistent_string_promotion_post_disposition_history_v13'",
}
for a,b in changes.items():new=change(new,a,b)
# Shared provider integration. Every alteration is exact and source-only.
new=change(new,"for k in ('plan','guard','outer','source_peer')","for k in ('plan','guard','outer','source_peer','prepared_context','prepared_context_root','prepared_context_peer')")
new=change(new,'def bind_audit_outputs(binding,memory,history,checked,legacy):','def bind_audit_outputs(binding,memory,history,checked,legacy,representation_provider):')
new=change(new,'\n portable_decoder_job(binding,memory,selected,checked,legacy)','\n portable_decoder_job(binding,memory,selected,checked,legacy,representation_provider)')
new=change(new,'def portable_decoder_job(binding,memory,selected,checked,legacy):','def portable_decoder_job(binding,memory,selected,checked,legacy,representation_provider):')
new=change(new," memory.map(recipe['exact_input_sha256'])", " scope=representation_provider.open_whole_map('mat.portable_decoder_job.recipe_inputs',outcome['recipe'],recipe['exact_input_sha256'])\n for path,pinned_sha in recipe['exact_input_sha256'].items():\n  if path in scope.represented_refs:scope.file(path,pinned_sha)\n  else:memory.file(path,pinned_sha)\n scope.finish()")
# Move the identical selected history construction before Inputs/owner creation.
prep=parts(new)['prepare'];history_start=prep.index(" history={'schema':")
history_end=prep.index(' history_ref=memory.add_history(history)')+len(' history_ref=memory.add_history(history)')
history_block=prep[history_start:history_end]
new=change(new,history_block+'\n','')
inputs_line=" inputs=h['Inputs'](snapshot,memory,memory.pins,checked['post']['strict_json']);inputs.all();h['source_reviews'](inputs)"
new=change(new,inputs_line,history_block+'\n'+inputs_line+"\n representation_provider=h['new_representation_provider'](inputs)\n representation_provider.assert_same_physical_map(memory.pins,memory.buffers)\n representation_provider.begin_phase('materializer.prepare')")
new=change(new," context=h['bundle_checks'](inputs,binding['auditor_bundle'],checked,legacy,previous)"," context=h['bundle_checks'](inputs,binding['auditor_bundle'],checked,legacy,previous,representation_provider=representation_provider)")
new=change(new," leaders,pids,last,sessions=h['later_history'](memory,history_ref,context,legacy,checked['post']['strict_json'])"," leaders,pids,last,sessions=h['later_history'](memory,history_ref,context,legacy,checked['post']['strict_json'],representation_provider=representation_provider)")
new=change(new,' bind_audit_outputs(binding,memory,history,checked,legacy);representation=archive_bytes(binding,memory)'," bind_audit_outputs(binding,memory,history,checked,legacy,representation_provider);representation=archive_bytes(binding,memory)\n historical_representation=representation_provider.finish_phase()\n memory._representation_provider=representation_provider")
new=change(new," result={'schema':'persistent_string_promotion_v8_boundary_preparation_v1'"," result={'schema':'persistent_string_promotion_v13_boundary_preparation_v1'")
new=change(new,"'post_disposition_sessions':sessions,'archive_representation':representation,","'post_disposition_sessions':sessions,'archive_representation':representation,\n  'historical_representation':historical_representation,")
new=change(new,' return result,memory,checked,legacy,plan,base,previous',' return seal_prepared_context(binding,buffers,(result,memory,checked,legacy,plan,base,previous))')
new=change(new,'def materialize(binding,buffers,issuance):','def materialize(binding,buffers,issuance,*,prepared_context=None):')
new=change(new,' prepared,memory,checked,legacy,plan,base,previous=prepare(binding,buffers)'," if prepared_context is None:prepared_context=prepare(binding,buffers)\n else:prepared_context=reuse_prepared_context(binding,buffers,prepared_context)\n prepared,memory,checked,legacy,plan,base,previous=prepared_context\n representation_provider=memory._representation_provider\n representation_provider.assert_same_physical_map(memory.pins,memory.buffers)")
new=change(new," result=checked['recovery']['validate'](snapshot,memory,gate,gate_ref,plan,base,previous,legacy,checked)"," result=checked['recovery']['validate'](snapshot,memory,gate,gate_ref,plan,base,previous,legacy,checked,representation_provider=representation_provider)")
# Exact independently reviewed pure functions; no runtime import or new frame.
context_defs=parts(context)
assert set(context_defs)=={'seal_prepared_context','reuse_prepared_context'}
new+='\n\n'+'\n\n'.join(context_defs[name]for name in ('seal_prepared_context','reuse_prepared_context'))+'\n'
before,after=parts(old),parts(new);changed=sorted(k for k in before if before[k]!=after.get(k))
assert changed==['bind_audit_outputs','materialize','portable_decoder_job','prepare','retained_pure_functions','source_closure'],changed
assert set(after)-set(before)==set(context_defs)and set(before)<=set(after)
assert all(after[k]==before[k]for k in set(before)-set(changed))
assert after['Memory']==before['Memory']and after['RetainedSnapshot']==before['RetainedSnapshot']and after['archive_bytes']==before['archive_bytes']
assert all(after[name]==text for name,text in context_defs.items())
assert parts(read(*updated['helper']).decode())['Inputs']==parts(read(E/'persistent-string-promotion-recovery-gate-source-v13/routes/recovery_operational_v13.draft03.py').decode())['Inputs']
assert "def new_representation_provider(inputs):"in read(*updated['helper']).decode()

assert after['prepare'].count("for key in ('source_root','source_peer'):descriptor(ref(key))")==1
assert new.count('history_ref=memory.add_history(history)')==old.count('history_ref=memory.add_history(history)')==1
assert "'recorded_utc':binding['recorded_utc']"in after['prepare']
migration=read(*updated['source_migration']).decode();mn=[n for n in ast.parse(migration).body if isinstance(n,(ast.Assign,ast.FunctionDef,ast.ClassDef))]
names={n.name for n in mn if isinstance(n,(ast.FunctionDef,ast.ClassDef))};consts={n.targets[0].id for n in mn if isinstance(n,ast.Assign)}
for key in ('guard','outer'):
 raw=read(*updated[key]);selected=[n for n in ast.parse(raw).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name in names or isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in consts]
 assert [ast.dump(n,include_attributes=False)for n in selected]==[ast.dump(n,include_attributes=False)for n in mn]
ast.parse(new);out=H/'materialize_boundary.draft02.py'
with out.open('xb')as f:f.write(new.encode())
read(Path(__file__))
report={'schema':'promotion_boundary_materializer_v8_source_conservation_v2','baseline':{'path':str(oldpath),'sha256':checked[str(oldpath)]},'candidate':{'path':str(out),'sha256':digest(new.encode())},'checked_source_files':checked,'changed_functions':changed,'added_definitions':sorted(context_defs),'shared_preparation_owner_reused':True,'new_output_directory':str(E/'persistent-string-promotion-boundary-bindings-v10'),'historical_v8_v9_outputs_preserved':True,'historical_representation_result_field_added':True,'whole_parts_branch_byte_identical':True,'unchanged_definitions':sorted(set(before)-set(changed)),'changed_assignments':['OUTPUT','SOURCES'],'exact_replacements':changes,'memory_class_byte_identical_to_mat7':True,'review_descriptors_remaining_null':['source_root','source_peer'],'source_review_finalization':'Only two None SHA literals in SOURCES may be replaced after final independent/root V13 guard/outer clearance; no function, class or other assignment changes.','history_materialization':'Rootbinding recorded_utc and output-specific post-disposition-history.json construction retained. Schema v13 explicitly adds completed failed48634 and preserving87576. A sourcecandidate prefix is not the generated actual history.','all_count_byte_resource_lock_origin_caps_unchanged':True,'runtime_prepare_performed':False,'actual_gate_issued':False,'compiler_launch_authorized':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(H/'conservation-v2.json').open('xb')as f:f.write(encode(report))
print(json.dumps({'candidate':report['candidate'],'changed_functions':changed,'added_definitions':sorted(context_defs),'shared_preparation_owner_reused':True,'new_output_directory':str(E/'persistent-string-promotion-boundary-bindings-v10'),'historical_v8_v9_outputs_preserved':True,'historical_representation_result_field_added':True,'whole_parts_branch_byte_identical':True,'unchanged_definitions':len(report['unchanged_definitions']),'review_pins_null':True,'full_port_complete':False},sort_keys=True))
