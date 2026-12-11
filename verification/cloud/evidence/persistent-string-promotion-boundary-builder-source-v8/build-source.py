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
generation=json.loads(read(V/'integration/source-generation.json'))
updated={key:(generation[field]['path'],generation[field]['sha256'])for key,field in [('plan','plan'),('guard','guard'),('outer','outer'),('helper','helper'),('source_migration','migration')]}
updated.update(source_root=(str(C/'persistent-string-promotion-recovery-root-source-review-v13.json'),None),source_peer=(str(C/'persistent-string-promotion-recovery-independent-source-review-v13.json'),None))
for p,h in updated.values():
 if h is not None:read(p,h)
plan=json.loads(read(*updated['plan']));assert plan['schema']=='persistent_string_promotion_recovery_source_plan_v13'
assert len(plan['actual_anchors'])==18 and all(v is None for v in plan['actual_anchors'].values())
tree=ast.parse(old);node=next(n for n in tree.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='SOURCES');sources=ast.literal_eval(node.value);sources.update(updated)
new=change(old,ast.get_source_segment(old,node),'SOURCES = '+repr(sources))
changes={
 "OUTPUT = E+'/persistent-string-promotion-boundary-bindings-v7'":"OUTPUT = E+'/persistent-string-promotion-boundary-bindings-v8'",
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
before,after=parts(old),parts(new);changed=sorted(k for k in before if before[k]!=after.get(k))
assert set(before)==set(after)and changed==['prepare','retained_pure_functions','source_closure'],changed
assert all(after[k]==before[k]for k in set(before)-set(changed))
assert after['prepare'].count("for key in ('source_root','source_peer'):descriptor(ref(key))")==1
assert new.count('history_ref=memory.add_history(history)')==old.count('history_ref=memory.add_history(history)')==1
assert "'recorded_utc':binding['recorded_utc']"in after['prepare']
migration=read(*updated['source_migration']).decode();mn=[n for n in ast.parse(migration).body if isinstance(n,(ast.Assign,ast.FunctionDef,ast.ClassDef))]
names={n.name for n in mn if isinstance(n,(ast.FunctionDef,ast.ClassDef))};consts={n.targets[0].id for n in mn if isinstance(n,ast.Assign)}
for key in ('guard','outer'):
 raw=read(*updated[key]);selected=[n for n in ast.parse(raw).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name in names or isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in consts]
 assert [ast.dump(n,include_attributes=False)for n in selected]==[ast.dump(n,include_attributes=False)for n in mn]
ast.parse(new);out=H/'materialize_boundary.draft.py'
with out.open('xb')as f:f.write(new.encode())
read(Path(__file__))
report={'schema':'promotion_boundary_materializer_v8_source_conservation_v1','baseline':{'path':str(oldpath),'sha256':checked[str(oldpath)]},'candidate':{'path':str(out),'sha256':digest(new.encode())},'checked_source_files':checked,'changed_functions':changed,'unchanged_definitions':sorted(set(before)-set(changed)),'changed_assignments':['OUTPUT','SOURCES'],'exact_replacements':changes,'memory_class_byte_identical_to_mat7':True,'review_descriptors_remaining_null':['source_root','source_peer'],'source_review_finalization':'Only two None SHA literals in SOURCES may be replaced after final independent/root V13 guard/outer clearance; no function, class or other assignment changes.','history_materialization':'Rootbinding recorded_utc and output-specific post-disposition-history.json construction retained. Schema v13 explicitly adds completed failed48634 and preserving87576. A sourcecandidate prefix is not the generated actual history.','all_count_byte_resource_lock_origin_caps_unchanged':True,'runtime_prepare_performed':False,'actual_gate_issued':False,'compiler_launch_authorized':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(H/'conservation.json').open('xb')as f:f.write(encode(report))
print(json.dumps({'candidate':report['candidate'],'changed_functions':changed,'unchanged_definitions':len(report['unchanged_definitions']),'review_pins_null':True,'full_port_complete':False},sort_keys=True))
