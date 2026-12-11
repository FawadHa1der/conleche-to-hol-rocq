"""Derive inert MAT7 from frozen MAT6; no preparation, capture or payload reads."""
import ast,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=Path(__file__).parent;V=E/'persistent-string-promotion-recovery-gate-source-v12';checked={}
def digest(b):return hashlib.sha256(b).hexdigest()
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C) and p.suffix in ('.py','.json','.md','.txt')
 b=p.read_bytes();s=digest(b);assert h is None or h==s,(str(p),s,h);checked[str(p)]=s;return b
def encode(v):return (json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def change(s,a,b,n=1):assert s.count(a)==n,(a,s.count(a),n);return s.replace(a,b)
def parts(s):return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
oldpath=E/'persistent-string-promotion-boundary-builder-source-v6/materialize_boundary.py';old=read(oldpath,'ad1f2a7f47a02e1a6823122e16c463c037ca4bc730fd9c91b0ef1138e47f25cd').decode()
generation=json.loads(read(V/'integration/source-generation.json'))
updated={key:(generation[field]['path'],generation[field]['sha256'])for key,field in [('plan','plan'),('guard','guard'),('outer','outer'),('helper','helper'),('source_migration','migration')]}
updated.update(source_root=(str(C/'persistent-string-promotion-recovery-root-source-review-v12.json'),None),source_peer=(str(C/'persistent-string-promotion-recovery-independent-source-review-v12.json'),None))
for p,h in updated.values():
 if h is not None:read(p,h)
tree=ast.parse(old);node=next(n for n in tree.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='SOURCES');sources=ast.literal_eval(node.value);sources.update(updated)
new=change(old,ast.get_source_segment(old,node),'SOURCES = '+repr(sources))
changes={
 "OUTPUT = E+'/persistent-string-promotion-boundary-bindings-v6'":"OUTPUT = E+'/persistent-string-promotion-boundary-bindings-v7'",
 "0<len(pins)<=8192":"0<len(pins)<=16384",
 "len(self.pins)<8192":"len(self.pins)<16384",
 "'exact V11 embedded migration source differs'":"'exact V12 embedded migration source differs'",
 "'<pinned V11 historical/current source migration>'":"'<pinned V12 historical/current source migration>'",
 'def source_closure(memory,plan,guard,loop_provenance,pool_provenance):':'def source_closure(memory,plan,guard,loop_provenance,pool_provenance,new_pool_provenance):',
 "root['schema']=='persistent_string_promotion_recovery_root_source_review_v11'":"root['schema']=='persistent_string_promotion_recovery_root_source_review_v12'",
 "guard['V11PoolHistoricalSourceView'](memory,'bound',pool_provenance),'bound',loop_provenance))":"guard['V11PoolHistoricalSourceView'](guard['V12PoolHistoricalSourceView'](memory,'bound',new_pool_provenance),'bound',pool_provenance),'bound',loop_provenance))",
 "plan['schema']=='persistent_string_promotion_recovery_source_plan_v11'":"plan['schema']=='persistent_string_promotion_recovery_source_plan_v12'",
 " pool_provenance=legacy['v11_pool_provenance'](memory,{'jobs':binding['post_disposition_jobs']})\n root=source_closure(memory,plan,guard,loop_provenance,pool_provenance)":" new_pool_provenance=legacy['v12_pool_provenance'](memory,{'jobs':binding['post_disposition_jobs']})\n pool_provenance=legacy['v12_prior_pool_provenance'](memory,{'jobs':binding['post_disposition_jobs']})\n root=source_closure(memory,plan,guard,loop_provenance,pool_provenance,new_pool_provenance)",
 " base,_=legacy['v11_verify_current_recipe'](snapshot,plan,base,loop_provenance,pool_provenance)":" base,_=legacy['v12_verify_current_recipe'](snapshot,plan,base,loop_provenance,pool_provenance,new_pool_provenance)",
 " history={'schema':'persistent_string_promotion_post_disposition_history_v7'":" history={'schema':'persistent_string_promotion_post_disposition_history_v12'",
}
for a,b in changes.items():new=change(new,a,b)
before,after=parts(old),parts(new);changed=sorted(k for k in before if before[k]!=after.get(k))
assert set(before)==set(after) and changed==['Memory','prepare','retained_pure_functions','source_closure'],changed
assert digest(after['Memory'].encode())=='9bf7de85fcb53d4952925890f73727d4d476e20471be0722a6a293b2ad467192'
assert after['prepare'].count("for key in ('source_root','source_peer'):descriptor(ref(key))")==1
assert new.count("history_ref=memory.add_history(history)")==old.count("history_ref=memory.add_history(history)")==1
assert "'recorded_utc':binding['recorded_utc']" in after['prepare']
assert all(after[k]==before[k]for k in ('RetainedSnapshot','prepared_snapshot','materialize','runner_policy','archive_bytes'))
migration=read(*updated['source_migration']).decode();mn=[n for n in ast.parse(migration).body if isinstance(n,(ast.Assign,ast.FunctionDef,ast.ClassDef))]
names={n.name for n in mn if isinstance(n,(ast.FunctionDef,ast.ClassDef))};consts={n.targets[0].id for n in mn if isinstance(n,ast.Assign)}
for key in ('guard','outer'):
 raw=read(*updated[key]);selected=[n for n in ast.parse(raw).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name in names or isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in consts]
 assert [ast.dump(n,include_attributes=False)for n in selected]==[ast.dump(n,include_attributes=False)for n in mn]
ast.parse(new);out=H/'materialize_boundary.draft.py'
with out.open('xb')as f:f.write(new.encode())
read(Path(__file__))
report={'schema':'promotion_boundary_materializer_v7_source_conservation_v1','baseline':{'path':str(oldpath),'sha256':checked[str(oldpath)]},'candidate':{'path':str(out),'sha256':digest(new.encode())},'checked_source_files':checked,'changed_functions':changed,'unchanged_definitions':sorted(set(before)-set(changed)),'changed_assignments':['OUTPUT','SOURCES'],'exact_replacements':changes,'memory_class_matches_independent_count_design':'9bf7de85fcb53d4952925890f73727d4d476e20471be0722a6a293b2ad467192','review_descriptors_remaining_null':['source_root','source_peer'],'source_review_finalization':'Only two None SHA literals in SOURCES may be replaced after final independent/root V12 guard/outer clearance; no function, class or other assignment changes.','history_materialization':'Existing rootbinding recorded_utc and OUTPUT/post-disposition-history.json construction retained; new schema v12 explicitly supports typed direct CLI jobs. Sourcecandidate prefix hash is never claimed as generated actual history.','all_byte_resource_lock_origin_caps_unchanged':True,'runtime_prepare_performed':False,'actual_gate_issued':False,'compiler_launch_authorized':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(H/'conservation.json').open('xb')as f:f.write(encode(report))
print(json.dumps({'candidate':report['candidate'],'changed_functions':changed,'unchanged_definitions':len(report['unchanged_definitions']),'review_pins_null':True,'full_port_complete':False},sort_keys=True))
