from pathlib import Path
import ast, datetime, fcntl, hashlib, json
W=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight');L=W/'port/verification/logs'
def sha(p):
 with Path(p).open('rb')as f:
  fcntl.fcntl(f.fileno(),48,1);return hashlib.file_digest(f,'sha256').hexdigest()
def pin(p):return dict(path=str(p),sha256=sha(p))
H=L/'hol-native-dynamic-restore-stage2-proof-v4.py';P=L/'hol-native-dynamic-restore-stage2-proof-proposal-v4.json'
assert sha(H)=='ddcce757cbce09445d3390e567aa1aa662ac811d0ec92077d57f88834da2326b'
assert sha(P)=='4083a1029d9499e4e46bda5f5ed447a6971f05cd78b0f54ed89c8da4dc736080'
d=json.loads(P.read_text());old=json.loads((L/'hol-native-dynamic-restore-stage2-proof-proposal-v3.json').read_text())
assert d['status']=='reviewed_ready_for_proof' and len(d['pinned_files'])==12108
for p,h in d['pinned_files'].items():assert Path(p).is_absolute()and sha(p)==h,p
fields=['compiled_target_receipt','compiled_target_review','compiled_target_root_review','control_build_receipt','control_compiled_review','control_compiled_root_review']
for k in fields:
 e=d[k];assert set(e)=={'path','sha256'} and d['pinned_files'][e['path']]==e['sha256']
for key in ['expected_exports','exact_export_quotations','expected_declaration_names','exact_declaration_quotations','expected_registration_witnesses','expected_new_types','expected_prestate','expected_baseline_units','parent_authentication','old_parent_identity','old_session_directory','old_checkpoint','accepted_parent_endpoint','nonce','required_old_log_markers','forbidden_markers','limits','runtime_acceptance']:
 assert d[key]==old[key],key
assert d['limits']==dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
actual=[]
for key,outkey in [('compiled_target_receipt','pending_prerequisite_outputs'),('control_build_receipt','pending_controls')]:
 r=json.loads(Path(d[key]['path']).read_text())
 assert len(r['new_source_outputs'])==len(d[outkey])
 for a,b in zip(r['new_source_outputs'],d[outkey]):
  for k in ['unit','source','source_sha256','cmo','cmo_sha256','cmi','cmi_sha256','self_crc']:assert a[k]==b[k],(a['unit'],k)
  actual.append(a)
assert len(actual)==35 and len({x['unit']for x in actual})==35
ordered=[actual[33]]+actual[:33]+[actual[34]]
assert d['load_units']==[x['unit']for x in ordered] and d['load_objects']==[x['cmo']for x in ordered]
request=('\t'.join(d['load_objects'])+'\n').encode()
assert len(request)==d['request_bytes']==5589 and hashlib.sha256(request).hexdigest()==d['request_sha256']
assert not Path(d['request_directory']).exists() and not Path(d['new_session_directory']).exists()
def tree(p):
 t=ast.parse(p.read_text());t.body=[n for n in t.body if not(isinstance(n,ast.Expr)and isinstance(n.value,ast.Constant)and isinstance(n.value.value,str))];return t
t=tree(L/'hol-native-dynamic-restore-stage2-proof-v3.py')
for n in ast.walk(t):
 if isinstance(n,ast.Constant)and n.value=='hol-native-dynamic-restore-stage2-proof-proposal-v3.json':n.value='hol-native-dynamic-restore-stage2-proof-proposal-v4.json'
assert ast.dump(t,include_attributes=False)==ast.dump(tree(H),include_attributes=False)
reg=L/'hol-native-dynamic-restore-stage2-proof-v4-parser-regression.json'
tests=json.loads(reg.read_text());assert tests['runner_sha256']==sha(H)and tests['proposal_sha256']==sha(P)
assert tests['test_count']==28 and all(x['passed']for x in tests['tests'])
o=dict(status='passed_root_READYproof_source_and_artifact_review_fresh_runtime_and_independent_final_review_required',
 recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),helper=pin(H),proposal=pin(P),
 pins_rehashed=12108,all35_actual_source_CMO_CMI_selfCRC_fields_match_accepted_builds=True,
 all_six_receipt_review_gates_filled_and_rehashed=True,exact_ordered_request_sha256=d['request_sha256'],request_bytes=5589,
 whole_executable_AST_unchanged_except_proposal_basename=True,synthetic_parser_regression=pin(reg),synthetic_tests_passed=28,
 limits=d['limits'],expected_exports=146,expected_declarations=37,expected_registration_witnesses=46,
 expected_new_types=3,generated_definition_delta_not_assumed=True,
 process_or_FIFO_access_performed=False,current_parent_liveness_checked=False,HOL_proof_executed=False,
 accepted_HOL_registry=446,full_port_complete=False)
O=L/'hol-native-dynamic-restore-stage2-proof-root-launch-review-v4.json'
with O.open('x')as f:json.dump(o,f,indent=2);f.write('\n')
O.chmod(0o444);print(json.dumps(pin(O)))
