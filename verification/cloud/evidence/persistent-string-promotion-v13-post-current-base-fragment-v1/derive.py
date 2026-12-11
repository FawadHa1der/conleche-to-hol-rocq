"""Derive the inert V13/V8 current-plan fragment; no operational imports."""
import ast
import hashlib
import json
from pathlib import Path

R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-v13-post-current-base-fragment-v1'
BASE=E/'persistent-string-promotion-gate-materialization-root-post-source-v8/current_base.py'
MIGRATION=E/'persistent-string-promotion-recovery-gate-source-v13/source_migration.py'
RECIPE=C/'persistent-string-promotion-launch-candidate-v8.json'
PINS={str(BASE):'768cba84ccec3d95317ccc03767e732dda4eea4df47338b71af16c9ec884e401',str(MIGRATION):'b62997ab33ec7ed605cad3a560cb333ec1b6e4e6e6c0c6688e4acdcbfd46f3ed',str(RECIPE):'5c01f09e1a6e11931e67ee7fe826d4034ab3117aa3b4d54bd9eb629306b85e0b'}
CHANGES={
 'Pinned V10 projection from V12; specialize its one recipe-schema check to V7.':'Pinned V10 projection from V13; specialize its one recipe-schema check to V8.',
 "need(migration_ref==ref(E/'persistent-string-promotion-recovery-gate-source-v12/source_migration.py','520c1f0bd857c175ce05ad1edb3e0018a0fdda50c9745643e4525d815a9fa9b0'),'fixed V12 current-plan source')":"need(migration_ref==ref(E/'persistent-string-promotion-recovery-gate-source-v13/source_migration.py','b62997ab33ec7ed605cad3a560cb333ec1b6e4e6e6c0c6688e4acdcbfd46f3ed'),'fixed V13 current-plan source')",
 "schema_nodes[0].value='persistent_string_promotion_v7_recovery_source_plan_v1'":"schema_nodes[0].value='persistent_string_promotion_v8_recovery_source_plan_v1'",
 '<pinned V12 V10 projection with exact V7 schema>':'<pinned V13 V10 projection with exact V8 schema>',
}

def digest(raw):return hashlib.sha256(raw).hexdigest()
def encode(value):return (json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def read(path):
    raw=path.read_bytes();assert digest(raw)==PINS[str(path)];return raw
def write(path,raw):
    with path.open('xb')as stream:stream.write(raw)
    return {'path':str(path),'sha256':digest(raw)}

def main():
    baseline=read(BASE).decode();migration=read(MIGRATION).decode();recipe=json.loads(read(RECIPE))
    assert recipe['schema']=='persistent_string_promotion_v8_recovery_source_plan_v1'
    candidate=baseline
    for old,new in CHANGES.items():assert candidate.count(old)==1;candidate=candidate.replace(old,new)
    inverse=candidate
    for old,new in reversed(list(CHANGES.items())):assert inverse.count(new)==1;inverse=inverse.replace(new,old)
    assert inverse==baseline
    tree=ast.parse(candidate);assert len(tree.body)==1 and isinstance(tree.body[0],ast.FunctionDef)and tree.body[0].name=='current_base'
    selected=[node for node in ast.parse(migration).body if isinstance(node,ast.FunctionDef)and node.name=='v10_current_plan'];assert len(selected)==1
    function=ast.get_source_segment(migration,selected[0]);nodes=[node for node in ast.walk(selected[0])if isinstance(node,ast.Constant)and node.value=='persistent_string_promotion_v5_recovery_source_plan_v1'];assert len(nodes)==1
    source=write(H/'current_base.py',candidate.encode())
    report={'schema':'promotion_v13_post_current_base_fragment_derivation_v1','author':'/root/hol_next_execution_review/absence_v7_peer','source':source,'baseline':{'path':str(BASE),'sha256':PINS[str(BASE)]},'migration':{'path':str(MIGRATION),'sha256':PINS[str(MIGRATION)]},'current_recipe_source_context':{'path':str(RECIPE),'sha256':PINS[str(RECIPE)]},'selected_definition':'v10_current_plan','selected_definition_original_bytes_sha256':digest(function.encode()),'exact_substitutions':CHANGES,'inverse_substitution_byte_identical':True,'selected_function_schema_specialization':'Only the one recipe.schema V5 equality constant becomes V8; no other selected function AST node changes.','recipe_descriptor_flow':'Retain read.doc(plan[current_recipe]) and recipe/current_recipe equality from the frozen helper; no additional recipe pin predicate is inserted. The exact current V8 recipe descriptor is source context, and surrounding post consumer must authenticate the current plan and its recipe descriptor.','all_other_source_predicates_preserved':True,'operational_modules_imported':False,'post_or_acceptance_executed':False,'source_review_passed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
    report_ref=write(H/'derivation.json',encode(report))
    print(json.dumps({'source':source,'derivation':report_ref,'source_only':True,'execution_authorization':False,'full_port_complete':False},sort_keys=True))

if __name__=='__main__':main()
