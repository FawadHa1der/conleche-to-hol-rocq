from pathlib import Path
import datetime,fcntl,hashlib,json
R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight');L=R/'port/verification/logs'
def sha(p):
 with Path(p).open('rb')as f:
  fcntl.fcntl(f.fileno(),48,1);return hashlib.file_digest(f,'sha256').hexdigest()
p7=L/'hol-native-dynamic-restore-stage2-build-proposal-v7.json';p8=L/'hol-native-dynamic-restore-stage2-build-proposal-v8.json'
assert sha(p7)=='ec446e1e20b139ce164aeee557c92d7aac522a99585a4e48cde42ce641b26ef1';assert sha(p8)=='d1fb1967e6d19749c74738793dea77b1c4ad35df0c1e6a64f0ec23ac04086497'
a=json.loads(p7.read_text());b=json.loads(p8.read_text())
assert sha(b['builder'])==b['builder_sha256']=='a61906e79de2b8a498700b02a97c8193741717bf584197d07a1e8a27463a51fc'
for p,h in b['pinned_files'].items():assert Path(p).is_absolute() and sha(p)==h,p
assert len(b['pinned_files'])==6217 and all(b['pinned_files'].get(p)==h for p,h in a['pinned_files'].items())
assert Path(a['builder']).read_text().replace('build-proposal-v7.json','build-proposal-v8.json')==Path(b['builder']).read_text()
for k in ['selected_interfaces','expected_interface_crcs','seeded_cohort_interface_crcs','forbidden_required_initialized_globals','compile_environment','limits','proof_limits','accepted_baseline','export_audit','safe_source_scan','interface_recovery','cohort_signature_recovery','signature_closure_recovery']:
 assert a[k]==b[k],k
assert len(a['new_sources'])==len(b['new_sources'])==33
pps={x['command'][x['command'].index('-pp')+1]for x in a['new_sources']if '-pp'in x['command']};assert len(pps)==1;pp=pps.pop()
for i,(x,y) in enumerate(zip(a['new_sources'],b['new_sources'])):
 assert {k:v for k,v in x.items()if k!='command'}=={k:v for k,v in y.items()if k!='command'}
 cmd=y['command'][:]
 if i==32:
  assert x['unit']=='Native_dynamic_restore_stage2_export_audit' and '-pp'not in x['command'] and cmd.count('-pp')==1;j=cmd.index('-pp');assert cmd[j+1]==pp;del cmd[j:j+2]
 assert [s.replace('build-v7','build-v8')for s in x['command']]==cmd
for unit,x in a['declared_interfaces'].items():
 y=b['declared_interfaces'][unit];assert {k:v for k,v in x.items()if k!='output'}=={k:v for k,v in y.items()if k!='output'};assert x['output'].replace('build-v7','build-v8')==y['output']
review=L/'hol-native-dynamic-restore-stage2-build-independent-review-v8.json';assert sha(review)=='5745d09cdc52e3e44c96d6b9b0d47ddae3047c84c5545389b262e2c10a3da158';assert not Path(b['build_directory']).exists()
result=dict(status='passed_root_v8_launch_review_no_job_started',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),proposal=dict(path=str(p8),sha256=sha(p8)),helper_sha256=b['builder_sha256'],independent_review=dict(path=str(review),sha256=sha(review)),all6217_absolute_pins_rehashed=True,all4750_v7_pins_retained=True,all33_source_bytes_and146_expected_terms37_declarations46_witnesses_unchanged=True,only_last_auditor_command_adds_existing_pinned_preprocessor=True,helper_only_changes_proposal_basename=True,all682_interfaces27_declared_inclusions_runtime_admissions_and_guards_unchanged=True,actual_parser_execution_and_final33_compatibility_still_required=True,fresh_memory_admission_required=True,full_port_complete=False)
out=L/'hol-native-dynamic-restore-stage2-build-root-launch-review-v8.json';assert not out.exists();out.write_text(json.dumps(result,indent=2)+'\n');print(sha(out))
