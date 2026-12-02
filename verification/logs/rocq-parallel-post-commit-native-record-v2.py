from pathlib import Path
import json,hashlib,re,datetime
r=Path('/work/port');b=Path('/tmp/conleche-render-corrected-main');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
mp='verification/logs/rocq-parallel-post-commit-closure-checkpoint.json'
assert not (r/mp).exists(), 'refuse to overwrite accepted4418 checkpoint'
load=lambda key:json.loads(Path('/tmp/conleche-main4418-'+key+'.json').read_text())
frozen=load('frozen');mods=load('new');order=load('order');prior=load('prior-verified');parts=[]
assert len(frozen)==4420 and len(mods)==8 and len(order)==4418
for p,h in frozen.items():
 assert sha(r/p)==h,p
 if p.endswith('.v'):assert(r/p).read_bytes()==(b/Path(p).name).read_bytes(),p
previous=json.loads((r/prior['checkpoint']).read_text());assert sha(r/prior['checkpoint'])==prior['checkpoint_sha256']
for n,pair in previous['objects'].items():
 for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(b/(n+ext))==pair[key],(n,ext,'prior')
lp='verification/logs/rocq-parallel-post-commit-closure-target-kernel.log';cpth='verification/logs/rocq-parallel-post-commit-closure-compile.log'
log=(r/lp).read_text();clog=(r/cpth).read_text()
for marker in ['* Axioms: <none>','* Constants/Inductives relying on type-in-type: <none>','* Constants/Inductives relying on unsafe (co)fixpoints: <none>','* Inductives whose positivity is assumed: <none>','MAIN4418_KERNEL_AUDIT exit=0']:assert marker in log,marker
assert not re.search(r'(^|\n)(?:Error:|Fatal error:|RESOURCE STOP)',log+clog)
ct,cp=re.search(r'MAIN4418_FIRSTCHECK_EVIDENCE_PASS seconds=([\d.]+) peakKiB=(\d+)',clog).groups()
kt,kp=re.search(r'MAIN4418_KERNEL_AUDIT exit=0 seconds=([\d.]+) peakKiB=(\d+)',log).groups()
mp='verification/logs/rocq-parallel-post-commit-closure-checkpoint.json'
proposal_path=Path('/tmp/conleche-main4418-native-audit-proposal.json')
assert sha(proposal_path)=='d9471d01acaf97125ff87494ec83f67f37ae384a1e91fa8019cb86c86a8c62bd'
proposal=json.loads(proposal_path.read_text());scope=proposal['scope']
assert scope.count('This packet is not proof acceptance.')==1
scope=scope.replace('This packet is not proof acceptance.','All eight new targets passed independent native kernel checking with exact audited dependency reuse; this checkpoint does not establish full-port completion.')
assert proposal['full_port_complete'] is False and proposal['final_recursive_audit_required']
raw_path=Path('/tmp/conleche-main4418-native-kernel-receipt.json')
assert sha(raw_path)=='85f32cf30abbba4ce1d0da9acde45cdb633fffbfd3cbc9458b2841fbc52b6343'
raw=json.loads(raw_path.read_text());assert raw['exit_code']==0 and raw['all_four_assumption_categories_empty'] and raw['checker_exited_and_reaped']
assert raw['proposal_sha256']==sha(proposal_path) and raw['helper_sha256']==proposal['helper_sha256']
assert raw['command']==proposal['command'] and raw['environment']==proposal['native_environment'] and raw['guards']==proposal['guards']
assert raw['monitor_error'] is None and raw['resource_stop'] is False
assert raw['new_objects']==proposal['new_objects'] and raw['final_recursive_audit_required'] and not raw['full_port_complete']
assert raw['new_objects']==load('audited-new-objects')
assert sha(r/lp)==raw['kernel_log_sha256']
m={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'Passed kernel audit of every new target with exact audited dependency reuse','audit_kind':'target-only with audited dependency reuse','fully_recursive_audited_module_count':3299,'final_recursive_audit_required':True,'module_count':4418,'new_modules':mods,'changed_prior_modules':[],'files':{p:h for p,h in frozen.items()if Path(p).stem in set(mods)or p in ['rocq/verify.sh','rocq/_CoqProject']},'retained_build':str(b),'kernel_log':lp,'kernel_log_sha256':sha(r/lp),'compile_log':cpth,'compile_log_sha256':sha(r/cpth),'compile_seconds':float(ct),'compile_peak_rss_kib':int(cp),'kernel_seconds':float(kt),'peak_rss_kib':int(kp),'ocamlrunparam':'o=20','compile_ocamlrunparam':'o=1','compile_resource_limit_kib':12582912,'compile_system_memory_free_percentage_floor':20,'compile_platform':'native macOS arm64; Rocq9.2/OCaml5.4.1; byte-identical Linux libraries','kernel_ocamlrunparam':'o=20','resource_limit_kib':12582912,'kernel_system_memory_free_percentage_floor':20,'kernel_platform':'native macOS arm64; independent coqchk9.2/OCaml5.4.1; byte-identical Linux libraries','assumption_categories':'all four empty','scope':scope,'previous_source_object_pairs_verified':4410,'prior_identity_check':prior,'unaffected_prior_objects_preserved':4410}
stopped=list(proposal['evidence_files'])+['verification/logs/rocq-parallel-post-commit-root-preaudit-review.json','verification/logs/proof-memory-review-20261202.json']
m['compile_evidence_kind']=proposal['compilation_evidence_kind']
m['successful_firstcheck_evidence']=proposal['firstcheck_successes']
m['full_port_complete']=False
m['native_audit_proposal']='verification/logs/rocq-parallel-post-commit-native-audit-proposal.json'
m['native_audit_proposal_sha256']=sha(r/m['native_audit_proposal'])
m['native_raw_receipt']='verification/logs/rocq-parallel-post-commit-native-kernel-receipt.json'
m['native_raw_receipt_sha256']=sha(r/m['native_raw_receipt'])
m['post_audit_supplemental_files']={p:sha(r/p)for p in ['verification/logs/rocq-parallel-post-commit-root-preaudit-review.json','verification/logs/proof-memory-review-20261202.json']}
m['controlled_local_build_evidence']={p:sha(r/p)for p in stopped}
m['kernel_command']=json.loads(next(line[len('COMMAND '):]for line in log.splitlines()if line.startswith('COMMAND ')))
m['kernel_checked_build']='/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/build'
m['kernel_objects_byte_identical_to_retained_build']=True
m['transcription_files']=dict(previous.get('transcription_files',{}));m['transcription_files'].update(load('record-extra'))
for p,h in m['transcription_files'].items():assert sha(r/p)==h,p
m['installed_library_inventory']=previous['installed_library_inventory']
for p,h in m['installed_library_inventory'].items():assert sha(Path(p))==h,p
audited_new=load('audited-new-objects');assert set(audited_new)==set(mods)
for n,pair in audited_new.items():
 for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(b/(n+ext))==pair[key],(n,ext,'audited target')
m['objects']={n:{'source_sha256':sha(b/(n+'.v')),'object_sha256':sha(b/(n+'.vo'))}for n in order};(r/mp).write_text(json.dumps(m,indent=2)+'\n')
paths=['rocq/'+n+'.v'for n in mods]+list(load('record-extra'))+['rocq/verify.sh','rocq/_CoqProject',mp,lp,cpth,'verification/RESULTS.json','verification/STATUS.md']
for name in parts:
 p=r/'verification/logs'/name;d=json.loads(p.read_text())
 for f,h in d['files'].items():assert {**frozen,**load('record-extra')}[f]==h,f
 for f,h in d.get('reviewed_source_hashes',{}).items():assert sha(r.parent/f)==h,f
 d['status']='target_kernel_audit_passed';d['audit']='All8 new modules independently kernel-checked with exact4410-module audited dependency reuse; all four assumption categories empty.';d['main_kernel_audit']={'status':'passed','audit_kind':'target-only with audited dependency reuse','module_count':4418,'new_targets':8,'recursive_base_modules':3299,'checkpoint':mp};p.write_text(json.dumps(d,indent=2)+'\n');paths.append('verification/logs/'+name)
j=json.loads((r/'verification/RESULTS.json').read_text());assert not j['full_port_complete']
for p,h in j['latest_rocq_source_sha256'].items():
 if p not in ['rocq/verify.sh','rocq/_CoqProject']:assert frozen[p]==h,p
j['latest_rocq_source_sha256']=frozen;j['latest_source_sha256'].update(frozen);j['latest_source_sha256'].update(load('record-extra'));j['recorded_utc']=m['recorded_utc']
j['latest_checks']['rocq_parallel_post_commit_closure']={'command':'Verify4410 prior source/object pairs and703 libraries, preserve8 successful firstcheck objects and kernel-check every new target; combined closure4418','exit_code':0,'log':lp.removeprefix('verification/'),'manifest':mp.removeprefix('verification/'),'scope':scope}
j['current_checked_boundaries']['rocq_main']=mp.removeprefix('verification/');(r/'verification/RESULTS.json').write_text(json.dumps(j,indent=2)+'\n')
p=r/'verification/STATUS.md';s=p.read_text()
a=s.index('Computed checking:');z=s.index('\n\n',a)
s=s[:a]+'Computed checking: '+scope+' Evidence: `logs/rocq-parallel-post-commit-closure-checkpoint.json`.'+s[z:]
s+='\nEight postcommit source modules passed independent native kernel audit with exact4,410-module audited dependency reuse in '+kt+'s at peak '+kp+'KiB; all four assumption categories are empty. Compilation evidence is the first3 successful modules from attempt04 and last5 from attempt05, with aggregate successful-module time '+ct+'s; stopped attempts remain preserved. No new controlled rebuild is claimed. All4,410 prior pairs,703 exact Linux libraries and4,420 proposed source/registration inputs match. '+scope+' The cumulative checked closure is4,418 modules; the latest full recursive audit remains3,299 modules and final integrated acceptance still requires a fresh recursive audit. Evidence: `logs/rocq-parallel-post-commit-closure-checkpoint.json`, `logs/rocq-parallel-post-commit-closure-target-kernel.log`.\n';p.write_text(s)
paths=list(dict.fromkeys(paths+stopped));(r/'verification/logs/.main4418-stage').write_bytes(b'\0'.join(p.encode()for p in paths)+b'\0');print('PASS4418 combined closure,4410exact reused dependencies,8kernel-checked targets;stagepaths',len(paths))
