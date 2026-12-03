from pathlib import Path
import json,hashlib,fcntl,datetime,shutil,importlib.util,re
R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port');N=R.parent/'.proof-native';L=R/'verification/logs';D=N/'x64-string-utf8-converse5677'
spec=importlib.util.spec_from_file_location('nullary_kernel',R/'verification/x64/verify_checker_string_utf8_converse_native.py');h=importlib.util.module_from_spec(spec);spec.loader.exec_module(h)
receipt=D/'native-checkpoint-attempt01.json';m=json.loads(receipt.read_text());a=m['audit'];assert not m['audit_pending'] and not m['full_port_complete'];assert a['exit_code']==0 and a['all_four_assumption_categories_empty'] and a['resource_stop'] is None and a['monitor_error'] is None
assert h.digest(Path(h.__file__))=='ceb01db6f01bdf1c9cce201d2ab5916ef9add5c633a9bcc410ae736567b9ad02'
assert h.digest(h.PROPOSAL)=='21b72ed7eb6f3394cf7b7db9a53ac9436026e9770fa7ec42a038db8a38f67a5c'
proposal=json.loads(h.PROPOSAL.read_text());assert a['command']==proposal['command'] and m['audit_guards']==h.GUARDS;assert m['native_audit_proposal_sha256']==h.digest(h.PROPOSAL)
previous={**json.loads(h.PRIOR.read_text())['dependencies'],**json.loads(h.PRIOR.read_text())['targets']};assert m['dependencies']==previous and len(previous)==5663
pairs={**m['dependencies'],**m['targets']};assert len(pairs)==5677 and len(m['canonical_object_stores'])==26 and len(m['targets'])==14 and len(m['imported_modules'])==13 and m['newly_compiled_module_count']==1;seen=set()
for st in m['canonical_object_stores']:
 assert {p.stem for p in Path(st['directory']).glob('*.vo')}==set(st['pairs'])
 assert seen.isdisjoint(st['pairs']);seen.update(st['pairs']);assert {n:pairs[n]for n in st['pairs']}==st['pairs'];h.base.check_pairs(Path(st['directory']),st['pairs'])
assert seen==set(pairs)
evidence={**m['files'],**m['supplemental_files']};h.base.check_files(evidence)
log=Path(a['kernel_log']);assert h.digest(log)==a['kernel_log_sha256'];raw=log.read_text();assert all(re.search(re.escape(label)+r'\s*<none>',raw)for label in h.CATEGORIES)
pre=L/'x64-string-utf8-converse-independent-preaudit.json';assert pre.exists();predata=json.loads(pre.read_text())
assert h.digest(pre)=='4c9bfe4dcd5f409dc21825fe814a6979fa8c2d39ecb3b5b44ca726471b92ba3d'
assert a['peak_rss_kib']<=h.GUARDS['rss_limit_kib'] and a['seconds']<=h.GUARDS['additional_time_limit_seconds']
assert a['minimum_host_actually_free_kib']>=h.GUARDS['host_actually_free_kib_floor'] and a['minimum_host_memory_free_percentage']>=h.GUARDS['host_memory_free_percentage_floor']
assert [a['command'][i+1] for i,x in enumerate(a['command']) if x=='-norec']==['ConLeche.'+n for n in h.TARGETS]
checkpoint=R/'verification/x64/checker-string-utf8-converse-checkpoint.json';outlog=L/'x64-5677-string-utf8-converse-native-kernel.log';assert not checkpoint.exists() and not outlog.exists();shutil.copyfile(receipt,checkpoint);shutil.copyfile(log,outlog);assert h.digest(checkpoint)==h.digest(receipt) and h.digest(outlog)==h.digest(log)
report=dict(recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),accepted_checkpoint=str(checkpoint.relative_to(R)),accepted_checkpoint_sha256=h.digest(checkpoint),native_receipt=str(receipt),native_receipt_sha256=h.digest(receipt),root_rehashed_pairs=len(pairs),disjoint_object_stores=26,root_rehashed_evidence_files=len(evidence),fresh_explicit_norec_targets=m['target_modules'],retained_previously_accepted_dependencies=5663,imported_main_targets_explicitly_rechecked=13,newly_compiled_targets_explicitly_rechecked=1,recursive_standard_roots=m['recursively_rechecked_standard_roots'],kernel_log=str(outlog.relative_to(R)),kernel_log_sha256=h.digest(outlog),audit=a,independent_preaudit=str(pre.relative_to(R)),independent_preaudit_sha256=h.digest(pre),scope=m['scope'],full_port_complete=False,final_recursive_audit_required=True)
p=L/'x64-string-utf8-converse-root-endpoint-review.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'accepted_checkpoint_sha256':h.digest(checkpoint),'root_review_sha256':h.digest(p),'pairs':len(pairs),'evidence_files':len(evidence),'audit':{k:a[k]for k in ['exit_code','seconds','peak_rss_kib','minimum_host_actually_free_kib','minimum_host_memory_free_percentage','all_four_assumption_categories_empty']}},indent=2))
