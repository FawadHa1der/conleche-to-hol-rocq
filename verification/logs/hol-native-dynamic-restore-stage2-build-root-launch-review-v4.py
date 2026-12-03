from pathlib import Path
import ast,datetime,fcntl,hashlib,json
R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight');L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  fcntl.fcntl(f.fileno(),48,1)
  for b in iter(lambda:f.read(65536),b''):h.update(b)
 return h.hexdigest()
p3=L/'hol-native-dynamic-restore-stage2-build-proposal-v3.json';p4=L/'hol-native-dynamic-restore-stage2-build-proposal-v4.json'
assert sha(p3)=='2ed7f29449b25cf8628366e19a9b21c17f466d7f754004b1c73fa80a1eba5b9f'
assert sha(p4)=='14a960ff4cdc2d5d122eef109a4aaf44795f53e592bfece25debecbcce649a3d'
a=json.loads(p3.read_text());b=json.loads(p4.read_text())
assert sha(b['builder'])==b['builder_sha256']=='d2c837866b640194d6614d8666c46a4eff5a5bc98cda6ae5898572075799c268'
for p,h in b['pinned_files'].items():assert sha(p)==h,p
assert len(b['pinned_files'])==3514
assert Path(a['builder']).read_text().replace('build-proposal-v3.json','build-proposal-v4.json')==Path(b['builder']).read_text()
for k in ['selected_interfaces','expected_interface_crcs','forbidden_required_initialized_globals','compile_environment','limits','proof_limits','accepted_baseline','export_audit','safe_source_scan','visibility_correction']:
 assert a[k]==b[k],k
assert len(a['new_sources'])==len(b['new_sources'])==33
for x,y in zip(a['new_sources'],b['new_sources']):
 assert {k:v for k,v in x.items()if k!='command'}=={k:v for k,v in y.items()if k!='command'}
 assert [s.replace('build-v3','build-v4')for s in x['command']]==y['command']
r=b['interface_recovery'];assert r['status']=='exact_original_interfaces_materialized_and_reviewed'
assert len(r['actual_artifacts'])==193 and r['actual_artifacts']==a['interface_recovery']['expected_original_artifacts']==r['expected_original_artifacts']
for field,expected in [('artifact_receipt','e6b70c6824a30158a262cd2e46eb8c9c92a59c6e85e21bcbaf241b7ccd7168f4'),('independent_review','9bd9de9d68102be8ccd94d56aaf3e80c920a4a53cf1a9dfb4195811e4cab189a'),('root_review','873be525b05be90368a85733b70658813c5fa4a33e8a0540067839a56c877ac3')]:
 pin=r[field];assert set(pin)=={'path','sha256'} and pin['sha256']==sha(pin['path'])==expected==b['pinned_files'][pin['path']]
assert not Path(b['build_directory']).exists()
result=dict(status='passed_root_v4_launch_source_review_no_job_started',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),proposal=dict(path=str(p4),sha256=sha(p4)),helper=dict(path=b['builder'],sha256=b['builder_sha256']),pinned_inputs_checked=3514,actual193_original_interfaces_and_three_review_pins_rechecked=True,all33source_bytes_order67opens_and_runtime_admissions_preserved=True,all623_signature_interfaces_and_full_crc_map_unchanged=True,helper_only_changes_proposal_filename_from_reviewed_v3=True,resource_guards_unchanged=True,fresh_directory_absent=True,compiler_or_proof_launched=False,independent_v4_review_required_before_launch=True,full_port_complete=False)
out=L/'hol-native-dynamic-restore-stage2-build-root-launch-review-v4.json';assert not out.exists();out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(review=str(out),sha256=sha(out))))
