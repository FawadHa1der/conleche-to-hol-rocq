"""Replace only RetainedSnapshot after preserving the exact V2 fictional refusal."""
import ast,difflib,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');E=R/'verification/cloud/evidence'
OLD=E/'persistent-string-promotion-boundary-builder-source-v2/materialize_boundary.py'
P=E/'persistent-string-promotion-boundary-builder-source-v3'
def sha(b):return hashlib.sha256(b).hexdigest()
old=OLD.read_bytes();assert sha(old)=='c0a124febe5343c087ab963fe3804a7c720226b9bbc939aad1f52aa576892d9b'
failure=(P/'v2-alias-refusal.json').read_bytes();assert sha(failure)=='39fb61e9589f5a1a9bb19278a0b5f4749c2db8b6c8b6433dc61e8e51039e11f6'
assert json.loads(failure)['expected_refusal_reproduced'] is True
tree=ast.parse(old);node=next(n for n in tree.body if isinstance(n,ast.ClassDef) and n.name=='RetainedSnapshot')
replacement=(P/'retained-snapshot-v3.py.txt').read_text();class_tree=ast.parse(replacement)
assert len(class_tree.body)==1 and isinstance(class_tree.body[0],ast.ClassDef) and class_tree.body[0].name=='RetainedSnapshot'
lines=old.decode().splitlines(keepends=True);new=''.join(lines[:node.lineno-1])+replacement+''.join(lines[node.end_lineno:])
newtree=ast.parse(new);compile(newtree,'<source-only V3 materializer>','exec')
def norm(t):return [ast.dump(n,include_attributes=False) for n in t.body if not(isinstance(n,ast.ClassDef) and n.name=='RetainedSnapshot')]
assert norm(tree)==norm(newtree)
olddefs={n.name:ast.dump(n,include_attributes=False) for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
newdefs={n.name:ast.dump(n,include_attributes=False) for n in newtree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
assert olddefs.keys()==newdefs.keys()
changed=[name for name in olddefs if olddefs[name]!=newdefs[name]];assert changed==['RetainedSnapshot']
target=P/'materialize_boundary.py'
with target.open('x') as f:f.write(new)
with (P/'materializer-v3-delta.diff').open('x') as f:f.write(''.join(difflib.unified_diff(old.decode().splitlines(keepends=True),new.splitlines(keepends=True),fromfile=str(OLD),tofile=str(target))))
result={'schema':'persistent_string_promotion_boundary_builder_v3_adapter_conservation_v1',
 'base':{'path':str(OLD),'sha256':sha(old)},'successor':{'path':str(target),'sha256':sha(new.encode())},
 'changed_top_level_definitions':changed,'unchanged_functions_and_classes':[n for n in olddefs if n not in changed],
 'all_other_module_AST_identical':True,'Memory_descriptor_Inputs_V6_V8_unchanged':True,
 'actual_plan_command_input_keys_or_root_maps_modified':False,'V2_refusal_preserved':True,
 'actual_binary_or_alias_opened':False,'actual_prepare_gate_or_guard_executed':False,'proof_acceptance':False,'full_port_complete':False}
with (P/'conservation.json').open('x') as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'source':result['successor'],'changed_top_level_definitions':changed,'unchanged_definition_count':len(olddefs)-1,'actual_operational_execution':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
