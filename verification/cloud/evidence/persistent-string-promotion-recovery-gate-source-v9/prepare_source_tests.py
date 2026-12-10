"""Adapt inherited fictional suites to V9 paths and the real shared closure API."""
import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');E=R/'verification/cloud/evidence';OLD=E/'persistent-string-promotion-recovery-gate-source-v8';H=E/'persistent-string-promotion-recovery-gate-source-v9'
replacements=[('recovery-gate-source-v8','recovery-gate-source-v9'),('recovery_operational_v8.py','recovery_operational_v9.py'),('launcher-candidate-v8.json','launcher-candidate-v9.json'),('launch-persistent-string-promotion-actual-v8.py','launch-persistent-string-promotion-actual-v9.py'),('run-persistent-string-promotion-guard-v8.py','run-persistent-string-promotion-guard-v9.py'),('recovery-root-source-review-v8.json','recovery-root-source-review-v9.json'),('persistent_string_promotion_recovery_root_source_review_v8','persistent_string_promotion_recovery_root_source_review_v9'),('persistent_string_promotion_recovery_source_plan_v8','persistent_string_promotion_recovery_source_plan_v9'),('outer_v8_additions.py','outer_v9_additions.py'),('guard_v8_additions.py','guard_v9_additions.py'),('test_operational_v8.py','test_operational_v9.py')]
rows=[]
for stem in ('operational','integration','parent_controls'):
    old=OLD/('test_'+stem+'_v8.py');target=H/('test_'+stem+'_v9.py');raw=old.read_bytes();source=raw.decode()
    for before,after in replacements:source=source.replace(before,after)
    notes=[]
    if stem=='operational':
        before="check('for path, digest in snapshot.files.items()' in ast.unparse(outer))"
        after='check("v9_validate_observed_input_closure(snapshot, canonical, gate[\'input_refs\'])" in ast.unparse(outer))'
        assert source.count(before)==1;source=source.replace(before,after);notes.append('structural closure assertion now requires exact shared helper call')
    if stem=='integration':
        before="def bind(self,p):events.append('snapshot.bind')";after=before+';return P(p),P(p)'
        assert source.count(before)==1;source=source.replace(before,after)
        needle=" node=next(n for n in ast.parse(SOURCES['outer_fragment']).body if isinstance(n,ast.FunctionDef) and n.name=='preflight_v7')"
        prefix=" closure_nodes=[n for n in ast.parse(SOURCES['outer_fragment']).body if isinstance(n,ast.FunctionDef)and n.name=='v9_validate_observed_input_closure' or isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id.startswith('V9_PYTHON_')for t in n.targets)]\n assert len(closure_nodes)==4\n exec(compile(ast.Module(body=closure_nodes,type_ignores=[]),'<exact V9 closure over fictional labels>','exec'),scope)\n"
        assert source.count(needle)==1;source=source.replace(needle,prefix+needle)
        notes.extend(['fictional Snapshot.bind returns the real two-label API','exact shared helper plus three fixed constants selected; no closure spy'])
    with target.open('xb')as f:f.write(source.encode())
    rows.append({'source':str(old),'source_sha256':hashlib.sha256(raw).hexdigest(),'target':str(target),'target_sha256':hashlib.sha256(source.encode()).hexdigest(),'additional_adaptations':notes})
with(H/'fixture-adaptations.json').open('x')as f:json.dump({'generation_replacements':replacements,'fixtures':rows,'all_inherited_mock_boundaries_retained':True,'actual_guard_outer_or_compiler_invoked':False,'proof_acceptance':False,'full_port_complete':False},f,sort_keys=True,indent=2);f.write('\n')
(H/'attempt01').mkdir()
print(json.dumps({'adapted_suites':3,'new_closure_uses_exact_source':True,'actual_guard_outer_or_compiler_invoked':False,'proof_acceptance':False,'full_port_complete':False}))
