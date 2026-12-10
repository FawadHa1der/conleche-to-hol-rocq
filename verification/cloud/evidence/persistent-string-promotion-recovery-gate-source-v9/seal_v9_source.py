"""Exclusive finite source seal; no actual bound payload reads or activation."""
import hashlib,json
from pathlib import Path
H=Path(__file__).resolve().parent;C=H.parents[1];R=C.parent.parent;E=C/'evidence';OLD=E/'persistent-string-promotion-recovery-gate-source-v8'
def sha(b):return hashlib.sha256(b).hexdigest()
def desc(p):
 b=p.read_bytes();return {'path':str(p.relative_to(R)),'sha256':sha(b),'bytes':len(b)}
def ref(p):return {'path':str(p),'sha256':desc(p)['sha256']}
def write(p,d):
 with p.open('xb')as f:f.write((json.dumps(d,indent=2,sort_keys=True,allow_nan=False)+'\n').encode())
 return desc(p)
assert not (H/'manifest.json').exists()
plan_path=C/'persistent-string-promotion-launcher-candidate-v9.json';plan=json.loads(plan_path.read_bytes())
outer=E/'launch-persistent-string-promotion-actual-v9.py';guard=E/'run-persistent-string-promotion-guard-v9.py'
assert ref(plan_path)['sha256']=='831a1f7c4a006b1d4154106467646d20b210e4f4c0cf235d60b64c6640296a4a'
assert ref(outer)['sha256']=='c56b5ef1ceab031936659f1c95c5d086150a3127f5d7303032e373a3fcfa9a6f'
assert ref(guard)['sha256']=='bd1b969ba85194df0a5438fa0d7ac7d62ada4ec83686f38e2dbb946b3b13823e'
assert len(plan['source_inputs'])==17 and len(plan['actual_anchors'])==18 and all(v is None for v in plan['actual_anchors'].values())
for p,h in plan['source_inputs'].items():assert sha(Path(p).read_bytes())==h,p
names=('operational_v9','integration_v9','parent_controls_v9','observed_closure');counts=[]
for name in names:
 d=json.loads((H/'attempt01'/f'{name}.stdout').read_bytes());assert d['all_passed'] is True and d['proof_acceptance'] is False and d['full_port_complete'] is False
 assert not (H/'attempt01'/f'{name}.stderr').read_bytes();counts.append(len(d['checks']))
 for p,h in d.get('source_pins',{}).items():assert sha(Path(p).read_bytes())==h,p
assert counts==[213,98,24,23]
collection=json.loads((H/'attempt01/tool-collection.json').read_bytes())
assert collection['preparation']['tool_result']['exit_code']==0 and len(collection['tests'])==4
assert all(r['status']=='fulfilled'and r['value']['tool_result']['exit_code']==0 for r in collection['tests'])
schemas=json.loads((OLD/'schemas.json').read_bytes());schemas['schema']='persistent_string_promotion_v9_exact_source_schemas_v1';write(H/'schemas.json',schemas)
gate=json.loads((OLD/'inert-root-gate.json').read_bytes());gate.update(plan=ref(plan_path),launcher=ref(outer),guard=ref(guard));assert len(gate)==26;write(H/'inert-root-gate.json',gate)
bindings=json.loads((OLD/'inert-actual-bindings.json').read_bytes());bindings['schema']='persistent_string_promotion_v9_inert_actual_bindings_v1';assert bindings['actual_anchors']==plan['actual_anchors'];write(H/'inert-actual-bindings.json',bindings)
controls=[C/'persistent-string-promotion-recovery-source-candidate-v8.json',OLD/'CONTRACT.md',OLD/'manifest.json',OLD/'freeze.json',OLD/'assemble_v8_sources.py',OLD/'outer_v8_additions.py',OLD/'guard_v8_additions.py',OLD/'test_operational_v8.py',OLD/'test_integration_v8.py',OLD/'test_parent_controls_v8.py',OLD/'schemas.json',OLD/'inert-root-gate.json',OLD/'inert-actual-bindings.json',OLD/'recovery_operational_v8.py',C/'persistent-string-promotion-launcher-candidate-v8.json',E/'launch-persistent-string-promotion-actual-v8.py',E/'run-persistent-string-promotion-guard-v8.py',C/'persistent-string-promotion-recovery-root-dispatch-source-rejection-v8.json',C/'persistent-string-promotion-recovery-outer-alias-independent-source-review-v1.json',E/'persistent-string-promotion-gate-materialization-independent-source-v1/OUTER_ALIAS_FINDING.md',E/'persistent-string-promotion-gate-materialization-independent-source-v1/outer-alias-closure-witness.json',E/'persistent-string-promotion-recovery-gate-source-v7/CONTRACT.md',E/'persistent-string-promotion-recovery-v7-archive-byte-scope-clarification-v1.md',E/'persistent-string-promotion-recovery-v7-gate-field-count-clarification-v1.md',C/'hol_remaining100_snapshot_v2.py',C/'linux_job.py']
candidate_path=C/'persistent-string-promotion-recovery-source-candidate-v9.json'
candidate={'schema':'persistent_string_promotion_recovery_source_candidate_v9','scope':'unactivated shared observed-input closure repair; unchanged V7 evidence protocol',
 'source_plan':desc(plan_path),'guard':desc(guard),'outer':desc(outer),'helper':desc(H/'recovery_operational_v9.py'),'observed_input_closure':desc(H/'observed_input_closure.py'),
 'contract':desc(H/'CONTRACT.md'),'schemas':desc(H/'schemas.json'),'conservation':desc(H/'conservation.json'),'source_inputs':plan['source_inputs'],
 'retained_source_and_failure_controls':[desc(p)for p in controls],'final_checks':[desc(H/'attempt01'/f'{n}.stdout')for n in names],'final_collection':desc(H/'attempt01/tool-collection.json'),
 'component_checks':213,'integration_checks':98,'parent_control_checks':24,'observed_closure_checks':23,'total_final_checks':358,
 'preexecution_fixture_draft_preserved':desc(H/'test_observed_closure.draft01.py'),'failed_executed_test_attempts':[],
 'actual_anchors':plan['actual_anchors'],'all_actual_anchors_null':True,'actual_alias_binary_or_payload_read':False,'actual_guard_outer_scan_capture_or_compiler_invoked':False,
 'source_review_pending':True,'root_source_review':None,'independent_source_review':None,'ready':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
write(candidate_path,candidate)
members={p for p in H.rglob('*')if p.is_file()and '__pycache__'not in p.parts};members.update(controls);members.update(Path(p)for p in plan['source_inputs']);members.update([plan_path,outer,guard,candidate_path])
rows=[desc(p)for p in sorted(members)]
manifest=write(H/'manifest.json',{'schema':'persistent_string_promotion_recovery_source_manifest_v9','source_only':True,'files':rows,'file_count':len(rows),'total_bytes':sum(x['bytes']for x in rows),'scope':'finite source/control whitelist; nested actual descriptors never followed','proof_acceptance':False,'full_port_complete':False})
freeze=write(H/'freeze.json',{'schema':'persistent_string_promotion_recovery_source_freeze_v9','manifest':manifest,'candidate':desc(candidate_path),'file_count':len(rows),'total_bytes':sum(x['bytes']for x in rows),'final_checks':358,'independent_source_review_pending':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
for row in rows:assert desc(R/row['path'])==row
print(json.dumps({'candidate':desc(candidate_path),'manifest':manifest,'freeze':freeze,'file_count':len(rows),'total_bytes':sum(x['bytes']for x in rows),'checks':358,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
