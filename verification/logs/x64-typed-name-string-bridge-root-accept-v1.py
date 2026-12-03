from pathlib import Path
import json,hashlib,fcntl,datetime,shutil,importlib.util,re
R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port');N=R.parent/'.proof-native';L=R/'verification/logs';D=N/'x64-typed-name-string-bridge5680'
spec=importlib.util.spec_from_file_location('nullary_kernel',R/'verification/x64/verify_checker_typed_name_string_bridge_native.py');h=importlib.util.module_from_spec(spec);spec.loader.exec_module(h)
receipt=D/'native-checkpoint-attempt02.json';m=json.loads(receipt.read_text());a=m['audit'];assert not m['audit_pending'] and not m['full_port_complete'];assert a['exit_code']==0 and a['all_four_assumption_categories_empty'] and a['resource_stop'] is None and a['monitor_error'] is None
assert h.digest(Path(h.__file__))=='a9fc1092b5e9b59bc51eea83021e0bba61091f91e8f341379a5b09281999f7c8'
assert h.digest(h.PROPOSAL)=='589f94d8eba0e7ecbc1b35440d2119a600350d04f2bc4253c5c8849feb00a2fc'
proposal=json.loads(h.PROPOSAL.read_text());assert a['command']==proposal['command'] and m['audit_guards']==h.GUARDS;assert m['native_audit_proposal_sha256']==h.digest(h.PROPOSAL)
previous={**json.loads(h.PRIOR.read_text())['dependencies'],**json.loads(h.PRIOR.read_text())['targets']};assert m['dependencies']==previous and len(previous)==5677
pairs={**m['dependencies'],**m['targets']};assert len(pairs)==5680 and len(m['canonical_object_stores'])==27 and len(m['targets'])==3 and not m['imported_modules'] and m['newly_compiled_module_count']==3;seen=set()
for st in m['canonical_object_stores']:
 assert {p.stem for p in Path(st['directory']).glob('*.vo')}==set(st['pairs'])
 assert seen.isdisjoint(st['pairs']);seen.update(st['pairs']);assert {n:pairs[n]for n in st['pairs']}==st['pairs'];h.base.check_pairs(Path(st['directory']),st['pairs'])
assert seen==set(pairs)
evidence={**m['files'],**m['supplemental_files']};h.base.check_files(evidence)
log=Path(a['kernel_log']);assert h.digest(log)==a['kernel_log_sha256'];raw=log.read_text();assert all(re.search(re.escape(label)+r'\s*<none>',raw)for label in h.CATEGORIES)
pre=L/'x64-typed-name-string-bridge-independent-preaudit.json';assert pre.exists();predata=json.loads(pre.read_text())
assert h.digest(pre)=='90ee980452d54750d03ad818f190d1abf01473069d53a8536835bccf30b6130f'
assert a['peak_rss_kib']<=h.GUARDS['rss_limit_kib'] and a['seconds']<=h.GUARDS['additional_time_limit_seconds']
assert a['minimum_host_actually_free_kib']>=h.GUARDS['host_actually_free_kib_floor'] and a['minimum_host_memory_free_percentage']>=h.GUARDS['host_memory_free_percentage_floor']
assert [a['command'][i+1] for i,x in enumerate(a['command']) if x=='-norec']==['ConLeche.'+n for n in h.TARGETS]
stop=L/'x64-typed-name-string-bridge-kernel-attempt01-host-stop.json';assert h.digest(stop)=='243c60d24ac10a86ee6890c331759363f9e333b1e1168f07728ab7f4573dcf47';stop_data=json.loads(stop.read_text());h.base.check_files(stop_data['files']);assert stop_data['guards_unchanged']==h.GUARDS and stop_data['accepted_pair_count_unchanged']==5677
checkpoint=R/'verification/x64/checker-typed-name-string-bridge-checkpoint.json';outlog=L/'x64-5680-typed-name-string-bridge-native-kernel.log';assert not checkpoint.exists() and not outlog.exists();shutil.copyfile(receipt,checkpoint);shutil.copyfile(log,outlog);assert h.digest(checkpoint)==h.digest(receipt) and h.digest(outlog)==h.digest(log)
report=dict(recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),accepted_checkpoint=str(checkpoint.relative_to(R)),accepted_checkpoint_sha256=h.digest(checkpoint),native_receipt=str(receipt),native_receipt_sha256=h.digest(receipt),root_rehashed_pairs=len(pairs),disjoint_object_stores=27,root_rehashed_evidence_files=len(evidence),fresh_explicit_norec_targets=m['target_modules'],retained_previously_accepted_dependencies=5677,imported_main_targets_explicitly_rechecked=0,newly_compiled_targets_explicitly_rechecked=3,recursive_standard_roots=m['recursively_rechecked_standard_roots'],kernel_log=str(outlog.relative_to(R)),kernel_log_sha256=h.digest(outlog),audit=a,independent_preaudit=str(pre.relative_to(R)),independent_preaudit_sha256=h.digest(pre),preserved_prior_host_stop=str(stop.relative_to(R)),preserved_prior_host_stop_sha256=h.digest(stop),kernel_attempts=2,prior_failed_attempt_accepted=False,scope=m['scope'],full_port_complete=False,final_recursive_audit_required=True)
p=L/'x64-typed-name-string-bridge-root-endpoint-review.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'accepted_checkpoint_sha256':h.digest(checkpoint),'root_review_sha256':h.digest(p),'pairs':len(pairs),'evidence_files':len(evidence),'audit':{k:a[k]for k in ['exit_code','seconds','peak_rss_kib','minimum_host_actually_free_kib','minimum_host_memory_free_percentage','all_four_assumption_categories_empty']}},indent=2))
