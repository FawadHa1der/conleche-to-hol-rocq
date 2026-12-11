"""Freeze finite source-only draft inputs; never follow artifact descriptors."""
from pathlib import Path
import ast,hashlib,json
H=Path(__file__).resolve().parent;C=H.parents[2];ROOT=C.parents[1]
def dig(path):
    b=path.read_bytes();return {'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
paths=set()
def add(path,expected=None):
    path=Path(path);assert path.is_relative_to(C),str(path)
    value=dig(path)
    if expected is not None:assert value['sha256']==expected,str(path)
    paths.add(path);return value
def doc(ref):
    p=Path(ref['path']);add(p,ref['sha256']);return json.loads(p.read_text())
old=C/'evidence/persistent-string-promotion-recovery-gate-source-v10'
add(old/'source_migration.py','54e6e9cfcd1ad403185e9bf238d5f5e919f1e5712b513945e311672dce9aecd5')
add(old/'recovery_operational_v10.py','424a4e0f78b1c93a16caa74087af226ab4819a2df175763dfd1c9c3ff2ff3685')
add(C/'evidence/persistent-string-promotion-v11-admission-design-v1.md','84ca749bd3c4649e18d8404603ca9e1392f4d79e50b59fa977625091a7eb6253')
v10=doc({'path':str(C/'persistent-string-promotion-launcher-candidate-v10.json'),'sha256':'a00b9adec7310d61dc34be81f20cfa4b6b995af12998e7c8253ab596d14f53eb'})
v5=doc(v10['current_recipe']);v6=doc({'path':str(C/'persistent-string-promotion-launch-candidate-v6.json'),'sha256':'6cb5364ce529e1e9ecb998cbc873891d7785840c0b01355c05faa38cf6d21ca1'})
for recipe in (v5,v6):
    for key in ('concrete_recipe','expected_request','source_delta','plan','pins','reuse_derivation'):doc(recipe[key])
    delta=doc(recipe['source_delta'])
    for key in ('old_plan','old_pins'):doc(delta[key])
doc(v6['pending_source_substitution'])
add(C/'persistent-string-promotion-v5-failure-root-metadata-disposition-v1.json','e4b5843198db776bafa6c439f156937501eca072faeebc172383422b20faf014')
add(C/'evidence/persistent-string-promotion-v5-failure-root-metadata-v1/retained/failed-attempt/receipt.json','65d940393f00dbb895a6f6076244c504dde2bb930718155444ba872529e852ad')
for p in H.iterdir():
    if p.is_file():add(p)
def defs(path):return {n.name:ast.dump(n,include_attributes=False)for n in ast.parse(path.read_text()).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
assert (H/'source_migration_v11.draft.py').read_bytes().startswith((old/'source_migration.py').read_bytes())
a,b=defs(old/'source_migration.py'),defs(H/'source_migration_v11.draft.py');assert all(b[k]==v for k,v in a.items())
a,b=defs(old/'recovery_operational_v10.py'),defs(H/'recovery_operational_v11.draft.py')
assert [k for k in a if a[k]!=b[k]]==['v10_historical_checked_map','later_history','validate']
assert dig(H/'source_migration_v11.draft.py')['sha256']=='695499401750145e313ac7b67ac21151e3259fa422468cdb0b9b67b5ec682d72'
assert dig(H/'recovery_operational_v11.draft.py')['sha256']=='c2d018e89fbf7bb29f4e1789ad5ab3cfaf8a2aadf59c1349a6b8c51179721d42'
first=json.loads((H/'fixture-results-attempt01.json').read_text());second=json.loads((H/'provenance-fixture-results-attempt01.json').read_text())
assert first['check_count']==62 and second['check_count']==27
manifest={'schema':'promotion_v11_held_source_manifest_v1','files':{str(p.relative_to(ROOT)):dig(p)for p in sorted(paths)}}
with(H/'manifest.json').open('x')as out:json.dump(manifest,out,sort_keys=True,indent=2);out.write('\n')
freeze={'schema':'promotion_v11_held_source_freeze_v1','status':'HELD','manifest':dig(H/'manifest.json'),
 'checked_files':len(paths),'checked_bytes':sum(v['bytes']for v in manifest['files'].values()),'author_checks':89,
 'source_candidate_ready':False,'actual_generation5_route_implemented':False,'production_guard_or_outer_generated':False,
 'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
with(H/'freeze.json').open('x')as out:json.dump(freeze,out,sort_keys=True,indent=2);out.write('\n')
print(json.dumps({**freeze,'freeze_sha256':dig(H/'freeze.json')['sha256']},sort_keys=True))
