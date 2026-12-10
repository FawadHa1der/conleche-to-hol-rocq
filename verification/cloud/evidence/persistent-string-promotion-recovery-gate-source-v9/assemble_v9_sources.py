"""Deterministic additive V9 assembly from frozen V8 fragments and V6 prefixes.
No assembled entry point, actual input, alias or interpreter is invoked.
"""
import ast,difflib,hashlib,json,re
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
OLD=E/'persistent-string-promotion-recovery-gate-source-v8';HERE=E/'persistent-string-promotion-recovery-gate-source-v9'
def sha(raw):return hashlib.sha256(raw).hexdigest()
def put(p,raw):
    with p.open('xb')as f:f.write(raw)
    return {'path':str(p),'sha256':sha(raw),'bytes':len(raw)}
def save(p,value):return put(p,(json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode())
def read(p,digest=None):
    raw=p.read_bytes();assert digest is None or sha(raw)==digest,str(p);return raw
substitutions=[('recovery-gate-source-v8','recovery-gate-source-v9'),('recovery_operational_v8.py','recovery_operational_v9.py'),('launcher-candidate-v8.json','launcher-candidate-v9.json'),('launch-persistent-string-promotion-actual-v8.py','launch-persistent-string-promotion-actual-v9.py'),('recovery-root-source-review-v8.json','recovery-root-source-review-v9.json'),('persistent_string_promotion_recovery_root_source_review_v8','persistent_string_promotion_recovery_root_source_review_v9'),('persistent_string_promotion_recovery_source_plan_v8','persistent_string_promotion_recovery_source_plan_v9')]
def generation(text):
    for before,after in substitutions:text=text.replace(before,after)
    return text
def constant(source,name,value):
    source,count=re.subn(r'^'+re.escape(name)+r"\s*=\s*'[0-9a-f]{64}'$",name+" = '"+value+"'",source,flags=re.M);assert count==1,(name,count);return source
helper=read(OLD/'recovery_operational_v8.py','bf174f0efc624744185db32f75a1abc375f6d8d6386eec45a5123e1ed75a4204')
helper_ref=put(HERE/'recovery_operational_v9.py',helper)
closure=read(HERE/'observed_input_closure.py');closure_ref={'path':str(HERE/'observed_input_closure.py'),'sha256':sha(closure)}
plan_before=read(C/'persistent-string-promotion-launcher-candidate-v8.json','9bb68ebb603d93eaadebe1cb4c3ae7f4e996cbb89add10adff0863ee64e0645e')
plan=json.loads(generation(plan_before.decode()));plan['source_inputs'][closure_ref['path']]=closure_ref['sha256']
assert plan['modules']['recovery']=={'path':helper_ref['path'],'sha256':helper_ref['sha256']}
assert len(plan['actual_anchors'])==18 and all(v is None for v in plan['actual_anchors'].values())
for k in ('ready','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'):assert plan[k]is False
plan_ref=save(C/'persistent-string-promotion-launcher-candidate-v9.json',plan)
outer_fragment=generation(read(OLD/'outer_v8_additions.py').decode())
needle="""    for path,digest in snapshot.files.items():
        require(path==str(canonical) or gate['input_refs'].get(path)==digest,
                'V7 finite map omits preimport, source, recipe or replayed historical input: '+path)
"""
assert outer_fragment.count(needle)==1
outer_fragment=outer_fragment.replace(needle,"    v9_validate_observed_input_closure(snapshot, canonical, gate['input_refs'])\n")
outer_fragment=closure.decode()+'\n\n'+constant(outer_fragment,'V7_PLAN_SHA',plan_ref['sha256'])
put(HERE/'outer_v9_additions.py',outer_fragment.encode())
def assemble(base_name,base_sha,fragment,output):
    base=read(E/base_name,base_sha);footer=b"if __name__=='__main__':main()\n";assert base.count(footer)==1
    raw=base.replace(footer,b'')+b'\n'+fragment+b"\n\nif __name__=='__main__':main_v7()\n"
    old=ast.parse(base);new=ast.parse(raw)
    assert ast.dump(ast.Module(body=old.body[:-1],type_ignores=[]),include_attributes=False)==ast.dump(ast.Module(body=new.body[:len(old.body)-1],type_ignores=[]),include_attributes=False)
    before={n.name:ast.dump(n,include_attributes=False)for n in old.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))};after={n.name:ast.dump(n,include_attributes=False)for n in new.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
    assert all(after[name]==value for name,value in before.items())
    return put(E/output,raw),{'role':output,'unchanged_V6_definition_count':len(before),'complete_V6_module_prefix_AST_identical':True}
outer_ref,outer_conservation=assemble('launch-persistent-string-promotion-actual-v6.py','15c8c5b4d9881ca6c3dbc00edd88b71ef993608a48a97ad8e7101fb19a6afc42',outer_fragment.encode(),'launch-persistent-string-promotion-actual-v9.py')
guard_fragment=generation(read(OLD/'guard_v8_additions.py').decode());guard_fragment=constant(guard_fragment,'V7_PLAN_SHA',plan_ref['sha256']);guard_fragment=constant(guard_fragment,'V7_OUTER_SHA',outer_ref['sha256'])
put(HERE/'guard_v9_additions.py',guard_fragment.encode())
guard_ref,guard_conservation=assemble('run-persistent-string-promotion-guard-v6.py','0b82cb6077fcac3e02fab68fe303c076a98b8ddfc46c7648cf217c0a07831700',guard_fragment.encode(),'run-persistent-string-promotion-guard-v9.py')
for name in ['outer','guard']:
    old_path=E/('launch-persistent-string-promotion-actual-v8.py'if name=='outer'else'run-persistent-string-promotion-guard-v8.py')
    new_path=E/('launch-persistent-string-promotion-actual-v9.py'if name=='outer'else'run-persistent-string-promotion-guard-v9.py')
    put(HERE/(name+'-delta.diff'),''.join(difflib.unified_diff(read(old_path).decode().splitlines(True),read(new_path).decode().splitlines(True),fromfile=str(old_path),tofile=str(new_path))).encode())
save(HERE/'conservation.json',{'schema':'persistent_string_promotion_recovery_v9_source_conservation_v1','records':[outer_conservation,guard_conservation],'unchanged_V6_definition_count':44,'recovery_helper_bytes_identical_to_V8':True,'generation_substitutions':substitutions,'only_outer_behavioral_delta':'replace observed-input closure loop with shared exact known-alias accounting predicate','new_shared_helper':closure_ref,'ordinary_V6_route_unchanged':True,'canonical_input_domain_unchanged':True,'Snapshot_lexical_and_physical_records_not_rewritten':True,'actual_alias_or_payload_read':False,'actual_guard_outer_or_compiler_invoked':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'plan':plan_ref,'recovery_helper':helper_ref,'observed_input_closure':closure_ref,'outer':outer_ref,'guard':guard_ref,'unchanged_V6_definitions':44,'actual_alias_or_payload_read':False,'actual_guard_outer_or_compiler_invoked':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}))
