"""Generate additive V4 source only from frozen V3 and reviewed adapter texts."""
import ast,difflib,hashlib,json,re,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
P=E/'persistent-string-promotion-boundary-builder-source-v4'
OLD=E/'persistent-string-promotion-boundary-builder-source-v3/materialize_boundary.py'
def sha(b):return hashlib.sha256(b).hexdigest()
assert len(sys.argv)==3 and all(re.fullmatch('[0-9a-f]{64}',s) for s in sys.argv[1:])
root_sha,peer_sha=sys.argv[1:]
for name,h in [('root',root_sha),('independent',peer_sha)]:
 raw=(C/('persistent-string-promotion-recovery-'+name+'-source-review-v9.json')).read_bytes()
 assert sha(raw)==h
old=OLD.read_bytes();assert sha(old)=='723bfaff98e69a26868b438e960b925df6a47ed51a9cb2a2d91befb5a963ab4f'
tree=ast.parse(old);new=old.decode()
adapter=(P/'retained-snapshot-v4.py.txt').read_bytes()
assert sha(adapter)=='dd2a798a937f95fb30f34057fd295b1f959ee943a80911c5d63062e4b6864116'
access=(P/'prepared-snapshot-access.py.txt').read_bytes()
assert sha(access)=='36747011cada051e83be3667a5af6689271570432082ad43cd66d0bec9fe552f'
def once(a,b):
 global new
 assert new.count(a)==1,(a,new.count(a));new=new.replace(a,b)
node=next(n for n in tree.body if isinstance(n,ast.ClassDef) and n.name=='RetainedSnapshot')
lines=old.decode().splitlines(keepends=True)
once(''.join(lines[node.lineno-1:node.end_lineno]),adapter.decode().rstrip()+'\n\n'+access.decode().rstrip()+'\n')
once('Pure finite V8 boundary materialization.','Pure finite V9 boundary materialization.')
once('reviewed V8 guard/outer','reviewed V9 guard/outer')
once("OUTPUT=E+'/persistent-string-promotion-boundary-bindings-v8'","OUTPUT=E+'/persistent-string-promotion-boundary-bindings-v9'")
for key,oldpath,newpath,oldsha,newsha in [
 ('plan','persistent-string-promotion-launcher-candidate-v8.json','persistent-string-promotion-launcher-candidate-v9.json','9bb68ebb603d93eaadebe1cb4c3ae7f4e996cbb89add10adff0863ee64e0645e','831a1f7c4a006b1d4154106467646d20b210e4f4c0cf235d60b64c6640296a4a'),
 ('guard','run-persistent-string-promotion-guard-v8.py','run-persistent-string-promotion-guard-v9.py','616c17459a62591ea81744115d01c20561ad0ea1bc41264abf94a2236fd20c6b','bd1b969ba85194df0a5438fa0d7ac7d62ada4ec83686f38e2dbb946b3b13823e'),
 ('outer','launch-persistent-string-promotion-actual-v8.py','launch-persistent-string-promotion-actual-v9.py','8618c9df51015b1215d8d374a443c88be3937d981ea8123d6562c7b98ecffcc1','c56b5ef1ceab031936659f1c95c5d086150a3127f5d7303032e373a3fcfa9a6f'),
 ('helper','persistent-string-promotion-recovery-gate-source-v8/recovery_operational_v8.py','persistent-string-promotion-recovery-gate-source-v9/recovery_operational_v9.py','bf174f0efc624744185db32f75a1abc375f6d8d6386eec45a5123e1ed75a4204','bf174f0efc624744185db32f75a1abc375f6d8d6386eec45a5123e1ed75a4204'),
 ('source_root','persistent-string-promotion-recovery-root-source-review-v8.json','persistent-string-promotion-recovery-root-source-review-v9.json','51d1bbabe78b622821f8bcbfb7c52722229951f74ffae8905b4684d8cd6b092b',root_sha),
 ('source_peer','persistent-string-promotion-recovery-independent-source-review-v8.json','persistent-string-promotion-recovery-independent-source-review-v9.json','3bf72e1d27e121a99942716351c1d6684e07853d96098689c0fddbd480e71d54',peer_sha)]:
 once('/'+oldpath+"','"+oldsha,"/"+newpath+"','"+newsha)
once(" 'legacy':("," 'observed_input_closure':(E+'/persistent-string-promotion-recovery-gate-source-v9/observed_input_closure.py','912b12de6cd7595fb7b3c96dadee84cb2991206c6abceb1e3b986e59732ae9d9'),\n 'legacy':(")
once(" return legacy,guard",''' # Select the exact shared outer predicate; no outer preflight or physical I/O runs.
 closure_constants={'V9_PYTHON_ALIAS','V9_PYTHON_CANONICAL','V9_PYTHON_SHA'}
 def closure_nodes(raw):
  return [n for n in ast.parse(raw).body if
   isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id in closure_constants
   or isinstance(n,ast.FunctionDef) and n.name=='v9_validate_observed_input_closure']
 nodes=closure_nodes(memory.raw(ref('outer')));standalone=closure_nodes(memory.raw(ref('observed_input_closure')))
 require(len(nodes)==4 and {n.targets[0].id for n in nodes if isinstance(n,ast.Assign)}==closure_constants and
         sum(isinstance(n,ast.FunctionDef) for n in nodes)==1,'exact V9 shared closure selection')
 require([ast.dump(n,include_attributes=False) for n in nodes]==[ast.dump(n,include_attributes=False) for n in standalone],
         'shared outer closure differs from reviewed standalone source')
 exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pinned V9 observed-input closure>','exec'),legacy)
 require(legacy['V9_PYTHON_ALIAS']==RetainedSnapshot.PYTHON_ALIAS and legacy['V9_PYTHON_CANONICAL']==PYTHON and
         legacy['V9_PYTHON_SHA']==PYTHON_SHA,'exact shared closure Python constants')
 return legacy,guard''')
once("'fixed pure V8 source-closure functions'","'fixed pure V9 source-closure functions'")
once("'<pinned V8 pure source closure>'","'<pinned V9 pure source closure>'")
once("'V8 root source review'","'V9 root source review'")
once("'persistent_string_promotion_recovery_root_source_review_v8'","'persistent_string_promotion_recovery_root_source_review_v9'")
once("'V8 source clearance'","'V9 source clearance'")
once("'V8 source peer binding'","'V9 source peer binding'")
once("'complete fixed V8 source checked map'","'complete fixed V9 source checked map'")
once(" memory=Memory(binding['input_refs'],buffers);checked=modules(memory);h=checked['recovery']",''' memory=Memory(binding['input_refs'],buffers);snapshot=RetainedSnapshot(memory)
 # Mirror the actual outer's explicit canonical interpreter observation before imports.
 snapshot.file(PYTHON,PYTHON_SHA)
 checked=modules(memory);h=checked['recovery']''')
once("plan['schema']=='persistent_string_promotion_recovery_source_plan_v8','fixed V8 source plan'","plan['schema']=='persistent_string_promotion_recovery_source_plan_v9','fixed V9 source plan'")
once(" base=memory.doc(plan['base_plan']);memory.map(base['source_pins']);snapshot=RetainedSnapshot(memory)",''' base=memory.doc(plan['base_plan']);memory.map(base['source_pins'])
 # Replay explicit completed reads of the authenticated preimport/source inputs.
 # This is not constructor auto-population and does not copy Memory.files.
 for path,(pinned_sha,_) in tuple(memory.inputs.items()):snapshot.file(path,pinned_sha)''')
once(" legacy['verify_recipe'](snapshot,base);previous=legacy['predecessors'](snapshot,base)"," legacy['verify_recipe'](snapshot,base);previous=legacy['predecessors'](snapshot,base)\n legacy['v9_validate_observed_input_closure'](snapshot,GATE_PATH,memory.pins)")
once(" return result,memory,checked,legacy,plan,base,previous",''' memory._prepared_snapshot=snapshot
 memory._prepared_snapshot_identity=(snapshot,snapshot.files)
 memory._prepared_snapshot_observations=dict(snapshot.files)
 prepared_snapshot(memory)
 return result,memory,checked,legacy,plan,base,previous''')
once(" prepared,memory,checked,legacy,plan,base,previous=prepare(binding,buffers)"," prepared,memory,checked,legacy,plan,base,previous=prepare(binding,buffers)\n snapshot=prepared_snapshot(memory)")
once(" result=checked['recovery']['validate'](RetainedSnapshot(memory),memory,gate,gate_ref,plan,base,previous,legacy,checked)"," legacy['v9_validate_observed_input_closure'](snapshot,GATE_PATH,gate['input_refs'])\n result=checked['recovery']['validate'](snapshot,memory,gate,gate_ref,plan,base,previous,legacy,checked)")
newtree=ast.parse(new);compile(newtree,'<source-only V4 materializer>','exec')
defs=lambda t:{n.name:ast.dump(n,include_attributes=False) for n in t.body if isinstance(n,(ast.ClassDef,ast.FunctionDef))}
od,nd=defs(tree),defs(newtree)
changed=[name for name in od if od[name]!=nd[name]]
assert changed==['RetainedSnapshot','retained_pure_functions','source_closure','prepare','materialize']
assert set(nd)-set(od)=={'prepared_snapshot'}
unchanged=[n for n in od if n not in changed]
target=P/'materialize_boundary.py'
with target.open('x') as f:f.write(new)
with (P/'materializer-v4-delta.diff').open('x') as f:f.write(''.join(difflib.unified_diff(old.decode().splitlines(keepends=True),new.splitlines(keepends=True),fromfile=str(OLD),tofile=str(target))))
result={'schema':'persistent_string_promotion_boundary_builder_v4_conservation_v1','base':{'path':str(OLD),'sha256':sha(old)},
 'successor':{'path':str(target),'sha256':sha(new.encode())},'changed_definitions':changed,'added_definitions':['prepared_snapshot'],
 'unchanged_definitions':unchanged,'canonical_Memory_and_descriptor_AST_unchanged':True,
 'source_root_sha256':root_sha,'source_peer_sha256':peer_sha,'complete_prepare_or_materialize_executed':False,
 'physical_identity_or_current_absence_observed':False,'proof_acceptance':False,'full_port_complete':False}
with (P/'conservation.json').open('x') as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps(result,sort_keys=True))
