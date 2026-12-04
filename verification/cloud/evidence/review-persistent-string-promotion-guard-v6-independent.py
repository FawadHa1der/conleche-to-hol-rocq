#!/usr/bin/env python3
"""Source metadata review plus copied pure guard harness; no actual guard call."""
import ast
import hashlib
import json
from pathlib import Path

R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';A=C/'evidence/persistent-string-promotion-guard-source-v6'
O=C/'evidence/persistent-string-promotion-guard-independent-v6';O.mkdir(exist_ok=True)
checks={}
def bind(p,digest=None,size=None):
    p=Path(p);assert p.is_relative_to(R)and p.suffix not in('.gz','.tar','.vo','.so','.a')
    b=p.read_bytes();h=hashlib.sha256(b).hexdigest()
    if digest is not None:assert h==digest,(str(p),h,digest)
    if size is not None:assert len(b)==size
    checks[str(p)]={'sha256':h,'bytes':len(b)};return b
def save(p,value):
    with p.open('x')as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')
candidate=json.loads(bind(C/'persistent-string-promotion-guard-candidate-v6.json','bc6d2f28235551cb65ddb4a3aa6eb7229f25e6fdfc59dbd94640f02baf947f1d'))
manifest=json.loads(bind(A/'manifest.json','dc52e3d6a7c37048d07537ddd1cd7ebfd75e41088a970763554a69352af5c34f'))
for p,row in manifest['files'].items():bind(p,row if type(row)is str else row['sha256'],None if type(row)is str else row.get('bytes'))
bindings=json.loads(bind(A/'static-bindings.json',candidate['static_bindings']['sha256']))
for p,digest in bindings['checked_repository_metadata_and_source'].items():bind(p,digest)
plan=json.loads(bind(candidate['plan']['path'],candidate['plan']['sha256']))
recipe_review=json.loads(bind(plan['root_recipe_review']['path'],plan['root_recipe_review']['sha256']))
assert len(recipe_review['checked_files'])==recipe_review['checked_inputs']==986
external=[]
for p,digest in recipe_review['checked_files'].items():
    if Path(p).is_relative_to(R):bind(p,digest)
    else:external.append({'path':p,'sha256':digest})
assert external==bindings['original_generated_source_descriptors_unopened']
assert len(external)==3
source=bind(candidate['guard']['path'],candidate['guard']['sha256']);tree=ast.parse(source)
defs={n.name:n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
main=ast.unparse(defs['main'])
assert main.index('bound.finish()')<main.index('for name, content in helpers.items()')<main.index('sys.argv =')
assert "source = bound.bind(LAUNCHER, LAUNCHER_SHA)"in main
assert "exec(compile(content, module.__file__, 'exec', dont_inherit=True, optimize=0), module.__dict__)"in main
assert "exec(compile(source, str(LAUNCHER), 'exec', dont_inherit=True, optimize=0)"in main
assert 'sys.modules[name] = module'in main
save(O/'static-checks.json',{'schema':'persistent_string_promotion_guard_v6_independent_static_v1','checked_files':checks,
    'recipe_map_entries':986,'repository_recipe_entries_rehashed':983,'external_generated_descriptors_unopened':external,
    'helper_and_launcher_compile_same_retained_buffers':True,'all_maps_and_final_identities_before_helper_dispatch':True,
    'actual_interpreter_receipt_generated_source_prefix_process_resource_lock_archive_reads':False,
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
original=bind(candidate['test_harness']['path'],candidate['test_harness']['sha256']).decode()
old="OUT=C/'evidence/persistent-string-promotion-guard-source-v6/final-pure-tests'"
new="OUT=C/'evidence/persistent-string-promotion-guard-independent-v6/author-rerun'"
assert original.count(old)==1
copy=O/'author-rerun.py'
with copy.open('x')as f:f.write(original.replace(old,new))
save(O/'rerun-transform.json',{'original':candidate['test_harness'],'copied_path':str(copy),'copied_sha256':hashlib.sha256(copy.read_bytes()).hexdigest(),'exact_only_substitution':{'before':old,'after':new},'actual_execution':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'checked_repository_refs':len(checks),'copied_harness':str(copy),'actual_reads':False}))
