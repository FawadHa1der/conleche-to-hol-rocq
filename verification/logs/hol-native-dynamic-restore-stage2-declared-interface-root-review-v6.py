from pathlib import Path
import ast,datetime,fcntl,hashlib,json
R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight');L=R/'port/verification/logs'
def sha(p):
 with Path(p).open('rb')as f:
  fcntl.fcntl(f.fileno(),48,1);return hashlib.file_digest(f,'sha256').hexdigest()
def read(n,h):
 p=L/n;assert sha(p)==h;return json.loads(p.read_text())
a=read('hol-native-dynamic-restore-stage2-build-proposal-v4.json','14a960ff4cdc2d5d122eef109a4aaf44795f53e592bfece25debecbcce649a3d')
b=read('hol-native-dynamic-restore-stage2-build-proposal-v6.json','32ec47a55db7ff8ea2580fd74217b2bf9a5d84dc1b4ca8a6e11330718983cc5b')
c=read('hol-native-dynamic-restore-stage2-signature-closure-coverage-v6.json','f42601cbd5f2d88d2e93938ebfcb523c162489e20902c1aa1e003b02a57e7623')
src=read('hol-native-dynamic-restore-stage2-declared-interface-source-review-v5.json','e931c7cd38f2e3305ec14a7cb8aff639bfc11ae84dd9feed077444e5b2d230c8')
for path,h in b['pinned_files'].items():assert Path(path).is_absolute() and sha(path)==h,path
assert len(b['pinned_files'])==4708 and sha(b['builder'])==b['builder_sha256']=='c45819a9e681aa3a0d7774f8125d11cfa53105cf6424cb99a486716e21adabd7'
for path,h in src['primary_sources'].items():assert sha(path)==h,path
assert len(b['selected_interfaces'])==len({x['unit']for x in b['selected_interfaces']})==682
assert b['selected_interfaces'][:623]==a['selected_interfaces']
selected={x['unit']:x for x in b['selected_interfaces']}
for k in ['expected_interface_crcs','forbidden_required_initialized_globals','compile_environment','limits','proof_limits','accepted_baseline','export_audit','safe_source_scan']:
 assert a[k]==b[k],k
for x,y in zip(a['new_sources'],b['new_sources']):
 assert {k:v for k,v in x.items()if k!='command'}=={k:v for k,v in y.items()if k!='command'}
 cmd=y['command'][:]
 if x['unit'] in b['declared_interfaces']:
  assert cmd.count('-cmi-file')==1;i=cmd.index('-cmi-file');assert cmd[i+1]==b['declared_interfaces'][x['unit']]['output'];del cmd[i:i+2]
 else:assert '-cmi-file' not in cmd
 assert [s.replace('build-v4','build-v6')for s in x['command']]==cmd
f=lambda p:{n.name:ast.dump(n,include_attributes=False)for n in ast.walk(ast.parse(Path(p).read_text()))if isinstance(n,ast.FunctionDef)}
assert len(f(a['builder']))==11 and f(a['builder'])==f(b['builder'])
receipts=[]
for filename,pin,count in [('cohort-signature-recovery-actual-v5.json','fda13254a855f667593beaf29ed655db161c3990a605aa84b2120b7ccdc14a5f',27),('signature-closure-recovery-actual-v6.json','e60043011df1e17b29e09d11dd3483310d82d6a1a0acfaa236c0c2520ed23755',32)]:
 q=read('hol-native-dynamic-restore-stage2-'+filename,pin);assert q['count']==len(q['files'])==count and q['exception'] is None
 assert q['container_state_before']==q['container_state_after'] and q['container_state_after']['Status']=='exited' and q['container_state_after']['Pid']==0
 for row in q['files']:
  assert sha(row['path'])==row['sha256']==selected[row['unit']]['sha256'];assert selected[row['unit']]['source']==row['path'];assert b['expected_interface_crcs'][row['unit']]==row['historical_expected_self_crc']
 receipts.append(dict(path=str(L/('hol-native-dynamic-restore-stage2-'+filename)),sha256=pin))
survey=R/'.proof-native/hol-restoration-v1/dynamic-restore-stage2-cohort-signature-survey-v5/signature-survey-checkpoint.json';assert sha(survey)=='6772147cac95efd1ccea2415cbbd66ac221356abeeda2ffb388a8a28e663e6d0';q=json.loads(survey.read_text());assert len(q['original_signatures'])==27 and q['metadata_survey_completed']
rows=0
for rec in q['original_signatures']:
 assert sha(rec['log'])==rec['log_sha256'] and sha(rec['path'])==rec['sha256']
 for unit,crc in rec['imports'].items():
  assert crc is not None and selected[unit]['expected_crc']==b['expected_interface_crcs'][unit]==crc
  rows+=1
assert rows==14348
assert set(b['declared_interfaces'])==set(b['seeded_cohort_interface_crcs'])=={x['unit']for x in q['original_signatures']}
for unit,d in b['declared_interfaces'].items():
 assert d['source']==selected[unit]['source'] and d['sha256']==selected[unit]['sha256'] and d['expected_crc']==selected[unit]['expected_crc']
 assert d['output']==str(Path(b['build_directory'])/(unit.lower()+'.cmi'))
assert b['status'].startswith('UNREADY') and b['signature_closure_recovery']['root_review'] is None
code=Path(b['builder']).read_text()
assert "('declared interface bytes changed',item['unit'])"in code
assert "assert selfcrc==d['seeded_cohort_interface_crcs'][item['unit']]"in code
assert 'final_import_compatibility' in code
result=dict(status='passed_root_declared_interface_source_and_actual_recovery_review_v6_still_UNREADY',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),proposal=dict(path=str(L/'hol-native-dynamic-restore-stage2-build-proposal-v6.json'),sha256=sha(L/'hol-native-dynamic-restore-stage2-build-proposal-v6.json')),source_helper_sha256=b['builder_sha256'],all4708_absolute_inputs_rehashed=True,recovery_receipts=receipts,all59_original_signatures_and_recorded_container_states_checked=True,selected_original_signature_count=682,measured_original_import_rows_covered=14348,declared_original_interfaces=27,all33_source_commands_only_supported_declared_interface_flag_and_fresh_directory_changes=True,all11_existing_functions_AST_identical=True,implementation_inclusion_and_delayed_checks_confirmed_from_pinned_typemod_source=True,raw_interface_bytes_and_seed_CRC_and_final_all33_import_gates_preserved=True,runtime_global_admissions_and_resource_guards_unchanged=True,frozen_v5_relative_path_defect_resolved_only_in_new_v6=True,no_compiler_HOL_or_proof_execution=True,separate_READY_materialization_and_independent_launch_review_required=True,full_port_complete=False)
p=L/'hol-native-dynamic-restore-stage2-declared-interface-root-review-v6.json';assert not p.exists();p.write_text(json.dumps(result,indent=2)+'\n');print(sha(p))
