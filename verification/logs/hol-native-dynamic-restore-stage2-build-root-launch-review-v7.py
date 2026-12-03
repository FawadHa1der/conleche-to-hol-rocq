from pathlib import Path
import datetime,fcntl,hashlib,json
R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight');L=R/'port/verification/logs'
def sha(p):
 with Path(p).open('rb')as f:
  fcntl.fcntl(f.fileno(),48,1);return hashlib.file_digest(f,'sha256').hexdigest()
p6=L/'hol-native-dynamic-restore-stage2-build-proposal-v6.json';p7=L/'hol-native-dynamic-restore-stage2-build-proposal-v7.json'
assert sha(p6)=='32ec47a55db7ff8ea2580fd74217b2bf9a5d84dc1b4ca8a6e11330718983cc5b'
assert sha(p7)=='ec446e1e20b139ce164aeee557c92d7aac522a99585a4e48cde42ce641b26ef1'
a=json.loads(p6.read_text());b=json.loads(p7.read_text())
assert sha(b['builder'])==b['builder_sha256']=='c1495c5ad6c50df25b6c15f96446afc6278e84296a25ea27979baeae46543689'
for p,h in b['pinned_files'].items():assert Path(p).is_absolute() and sha(p)==h,p
assert len(b['pinned_files'])==4750 and all(b['pinned_files'].get(p)==h for p,h in a['pinned_files'].items())
assert Path(a['builder']).read_text().replace('build-proposal-v6.json','build-proposal-v7.json')==Path(b['builder']).read_text()
for k in ['selected_interfaces','expected_interface_crcs','seeded_cohort_interface_crcs','forbidden_required_initialized_globals','compile_environment','limits','proof_limits','accepted_baseline','export_audit','safe_source_scan']:
 assert a[k]==b[k],k
assert len(a['new_sources'])==len(b['new_sources'])==33
for x,y in zip(a['new_sources'],b['new_sources']):
 assert {k:v for k,v in x.items()if k!='command'}=={k:v for k,v in y.items()if k!='command'}
 assert [s.replace('build-v6','build-v7')for s in x['command']]==y['command']
assert len(b['declared_interfaces'])==27
for unit,x in a['declared_interfaces'].items():
 y=b['declared_interfaces'][unit];assert {k:v for k,v in x.items()if k!='output'}=={k:v for k,v in y.items()if k!='output'}
 assert x['output'].replace('build-v6','build-v7')==y['output']
for k,n in [('interface_recovery',193),('cohort_signature_recovery',27),('signature_closure_recovery',32)]:
 r=b[k];assert not r['status'].startswith('UNREADY') and r['actual_artifacts']==r['expected_original_artifacts'] and len(r['actual_artifacts'])==n
 for f in ['artifact_receipt','independent_review','root_review']:
  pin=r[f];assert set(pin)=={'path','sha256'} and sha(pin['path'])==pin['sha256']==b['pinned_files'][pin['path']]
review=L/'hol-native-dynamic-restore-stage2-build-independent-review-v7.json';assert sha(review)=='d68307fedac332646dd81b494bfe97a890da931caa714e56b6712548d84931c3'
assert not Path(b['build_directory']).exists()
out=L/'hol-native-dynamic-restore-stage2-build-root-launch-review-v7.json';assert not out.exists()
d=dict(status='passed_root_READY_v7_launch_review_no_job_started',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),proposal=dict(path=str(p7),sha256=sha(p7)),helper=dict(path=b['builder'],sha256=b['builder_sha256']),independent_review=dict(path=str(review),sha256=sha(review)),all4750_absolute_pins_and_all4708_prior_pins_rechecked=True,exact682_selected_and27_declared_interfaces_unchanged=True,all33_sources_commands_opens_runtime_globals_unchanged_except_fresh_directory=True,helper_only_proposal_basename_delta=True,all_three_recovery_gates_materialized_and_rehashed=True,guards_unchanged=b['limits'],fresh_preflight_required=True,actual_build_or_HOL_not_launched=True,full_port_complete=False)
out.write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(dict(review=str(out),sha256=sha(out))))
