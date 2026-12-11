"""Bind completed static metadata in additive migration draft; no target execution."""
import ast,hashlib,json,pprint,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';D=Path(__file__).parent;OLD=D.parent/'draft01';checked={}
def read(p,d):
 p=Path(p);s=p.lstat();assert p.is_relative_to(C)and stat.S_ISREG(s.st_mode)and s.st_size<=16*2**20;b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==d;checked[str(p)]=d;return b
old=read(OLD/'source_migration_v13.draft.py','9bc2acffdbb6034440e5acd03ed86ece1bf2e42e50d8018997f930ce2931356c').decode();tree=ast.parse(old)
nodes={n.targets[0].id:n for n in tree.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
bindings=ast.literal_eval(nodes['V13_STATIC_PROVENANCE'].value)
newrefs={
 'canonical_promotion':{'path':str(C/'name-string-preparation-v7-canonical-source-promotion-v1.json'),'sha256':'72613becca21fbb5256cb23586ac39157d717acf36029977bba93b6dcbfe4296'},
 'v7_root_preservation_disposition':{'path':str(C/'persistent-string-promotion-generation7-failure-preservation-root-disposition-v1.json'),'sha256':'792d7bbcaca3536377628d7caf4ca5400697560f35e1760e07b6c143d08511da'},
 'v7_independent_preservation_review':{'path':str(C/'persistent-string-promotion-generation7-preservation-independent-actual-review-v1.json'),'sha256':'a9b6f0d2cf19f246c9e3ba9bbff20e9f1b8208861af7f3c1ef682a6d1c6fc1e1'}}
assert [k for k,v in bindings.items()if v is None]==sorted(newrefs)
for k,v in newrefs.items():assert bindings[k]is None;bindings[k]=v
records={k:json.loads(read(v['path'],v['sha256']))for k,v in bindings.items()}
assert records['canonical_promotion']['canonical_promotion_executed']is True and records['canonical_promotion']['candidate_compiled']is False and records['canonical_promotion']['physically_checked_current_source_count']==694 and records['canonical_promotion']['physically_checked_current_source_bytes']==3010307
assert records['v7_root_preservation_disposition']['independent_review']==bindings['v7_independent_preservation_review']and records['v7_root_preservation_disposition']['preserved_by_sessions']==[87576]
new=old
for name,value in [('V13_STATUS','SOURCE_CANDIDATE'),('V13_STATIC_PROVENANCE',bindings)]:
 segment=ast.get_source_segment(old,nodes[name]);assert new.count(segment)==1;new=new.replace(segment,name+' = '+pprint.pformat(value,sort_dicts=True,width=110))
def defs(s):return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
assert defs(old)==defs(new)and len(defs(new))==32
a=ast.parse(old).body;b=ast.parse(new).body;assert len(a)==len(b)
changed=[]
for x,y in zip(a,b):
 if ast.dump(x)!=ast.dump(y):assert isinstance(x,ast.Assign)and isinstance(x.targets[0],ast.Name);changed.append(x.targets[0].id)
assert changed==['V13_STATUS','V13_STATIC_PROVENANCE']
out=D/'source_migration_v13.draft.py';raw=new.encode()
with out.open('xb')as f:f.write(raw)
record={'schema':'persistent_string_promotion_v13_completed_static_migration_binding_v1','predecessor':{'path':str(OLD/'source_migration_v13.draft.py'),'sha256':'9bc2acffdbb6034440e5acd03ed86ece1bf2e42e50d8018997f930ce2931356c'},'source':{'path':str(out),'sha256':hashlib.sha256(raw).hexdigest()},'changed_assignments':changed,'all32_definition_bytes_unchanged':True,'static_provenance':bindings,'checked_files':checked,'history_prefix_and_combined_guard_outer_source_still_pending':True,'target_source_executed':False,'source_review_passed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(D/'source-generation.json').open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps(record,sort_keys=True))
