"""Freeze two local-pass pairs and a reviewed-monitor audit proposal; no proof execution."""
from pathlib import Path
import hashlib,json,re,difflib,ast
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native';S='rocq-parallel-order-signal'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def save(p,v):
 assert not p.exists(),p
 p.write_text(json.dumps(v,indent=2)+'\n' if isinstance(v,dict) else v)
oldP=L/'rocq-parallel-main-stored-drain-native-audit-proposal-v1.json';oldH=L/'rocq-parallel-main-stored-drain-native-kernel-v1.py';op=load(oldP)
assert sha(oldP)=='e83d69fb7d9be1c87306ee3a179eac8d778e081e408b36556b56249408c18f81'
assert sha(oldH)=='2980aa433550c63e382d1a0846a34c8f9c1ca211ed4dfc901b5d091eba6cc970'
C=L/'rocq-parallel-spawn-task-closure-checkpoint.json';c=load(C)
assert sha(C)=='b2d07312d4895a444c3da422f9f9cb487ea61389ea13700347283a819c6147fd'
first=load(L/(S+'-firstcheck-source-binding-v1.json'));last=load(L/(S+'-firstcheck-source-binding-v3.json'))
mods=first['new_source_order'];assert mods==['SourceParallelSpawnTaskOrder','SourceParallelSignalWaitValue']
sources={mods[0]:first['sources'][mods[0]],mods[1]:last['sources'][mods[1]]}
root=Path('/tmp')/(S+'-root-final-source-review-v1.json')
assert sha(root)=='b3b19e5320fffd381cf9f3bfcf74e3e8fcfa8f3ae822ce09b04161deb8a3d13c'
rootcopy=L/root.name;save(rootcopy,root.read_text())
SP=L/(S+'-final-source-binding-v1.json')
sp={'status':'both_local_firstchecks_passed_independent_kernel_pending','new_source_order':mods,'sources':sources,'original_binding':str(L/(S+'-firstcheck-source-binding-v1.json')),'original_binding_sha256':sha(L/(S+'-firstcheck-source-binding-v1.json')),'final_signal_binding':str(L/(S+'-firstcheck-source-binding-v3.json')),'final_signal_binding_sha256':sha(L/(S+'-firstcheck-source-binding-v3.json')),'root_final_source_review':str(rootcopy),'root_final_source_review_sha256':sha(rootcopy),'explicit_remaining_boundaries':first['explicit_remaining_boundaries'],'accepted_direct_provider_tables':first['accepted_direct_provider_tables'],'exact_corrections':['Order source unchanged.','Signal four S.Step/S.Runs applications use owner key only, matching actual retained Section parameters; no added premise.','Signal proof-local reserved binder Set renamed Write in two occurrences; no further statement/definition/import changes.'],'historical_status_note':'Original source plans said uncompiled. Both complete modules now locally compile; independent kernel acceptance is still pending.'}
save(SP,sp)
objects={};records={};snapshot=N/'main4428-successful-firstcheck-pairs';assert not snapshot.exists();snapshot.mkdir()
for name,attempt in zip(mods,[1,3]):
 receipt=L/(S+f'-firstcheck-attempt{attempt}-checkpoint.json');f=load(receipt);log=L/(S+f'-firstcheck-attempt{attempt}.log');stdout=L/(S+f'-firstcheck-attempt{attempt}-stdoutstderr.log')
 assert f['helper_exited_and_reaped'] and name in f['passed_modules'] and f['helper_exit_code']==(1 if attempt==1 else 0)
 pair={'source_sha256':f['outputs'][name]['.v'],'object_sha256':f['outputs'][name]['.vo']};objects[name]=pair
 for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:
  p=N/'build'/(name+ext);assert sha(p)==pair[key];(snapshot/p.name).write_bytes(p.read_bytes())
 assert sha(R/'rocq'/(name+'.v'))==pair['source_sha256']==sources[name]['sha256']
 m=re.search(r'^BUILD '+re.escape(name)+r'\n(?:(?!^BUILD ).)*?^EXIT 0 seconds ([0-9.]+) peakKiB (\d+) native_min_free_percentage (\d+)$',log.read_text(),re.M|re.S);assert m
 records[name]={'receipt':str(receipt),'receipt_sha256':sha(receipt),'log':str(log),'log_sha256':sha(log),'stdoutstderr':str(stdout),'stdoutstderr_sha256':sha(stdout),'overall_helper_exit_code':f['helper_exit_code'],'module_compiler_exit_code':0,'module_seconds':float(m[1]),'module_peak_rss_kib':int(m[2]),'module_minimum_memory_free_percentage':int(m[3])}
DF=L/(S+'-final-local-parameter-proof-diff-v1.diff')
save(DF,''.join(''.join(difflib.unified_diff(first['sources'][name]['source_text'].splitlines(True),sources[name]['source_text'].splitlines(True),fromfile='frozen-v1/'+name+'.v',tofile='local-pass/'+name+'.v')) for name in mods))
summary={'status':'both_local_firstchecks_passed_no_independent_kernel_yet','new_objects':objects,'records':records,'corrections':sp['exact_corrections'],'final_diff':str(DF),'final_diff_sha256':sha(DF),'all_three_attempts_preserved':True,'passed_Order_reused_not_rebuilt':True,'guards_unchanged':True,'historical_status_note':sp['historical_status_note']}
save(L/(S+'-local-firstcheck-summary-v1.json'),summary)
P=L/(S+'-native-audit-proposal-v1.json');H=L/(S+'-native-kernel-v1.py')
helper=oldH.read_text().replace(str(oldP),str(P)).replace('4424','4428').replace('4422','4426').replace("['SourceTypedRefReadOnlyValue', 'SourceParallelMainStoredDrain']",repr(mods))
ast.parse(helper);save(H,helper)
p={k:op[k] for k in ['native_provenance','native_provenance_sha256','native_checker','python_executable','native_environment','inherited_relevant_variables_expected','guards','actual_free_kib_admission_floor','fully_recursive_audited_module_count','final_recursive_audit_required','full_port_complete','registration_mutation','compiler_or_kernel_launched']}
p.update(status='prepared4428_two_target_kernel_audit_not_run',prior_checkpoint=str(C.relative_to(R)),prior_checkpoint_sha256=sha(C),prior_module_count=4426,module_count=4428,new_modules=mods,new_objects=objects,successful_source_object_snapshot=str(snapshot),firstcheck_records=records,firstcheck_evidence_kind='Order passed in overall failed attempt1 and was retained unchanged. Signal passed attempt3 after explicit Section-parameter applications and a proof-local reserved binder repair. Neither is independently kernel accepted yet.',source_plan=str(SP.relative_to(R)),source_plan_sha256=sha(SP),helper=str(H),helper_sha256=sha(H),predecessor_helper=str(oldH),predecessor_helper_sha256=sha(oldH),predecessor_proposal=str(oldP),predecessor_proposal_sha256=sha(oldP),scope='Ordered spawn ledger and task-cell/lane invariants from the same reachable state; commitWait logical value and safe empty-cell invariants for initial arming followed by signal-only reads. The concrete owner-selected take demonstrates why physical-cell equality is not a valid primitive foreign frame. No full driver/global-PC/native identity/marked install/termination result.',explicit_remaining_boundaries=sp['explicit_remaining_boundaries'],historical_status_note=sp['historical_status_note'],metadata_generator=str(Path(__file__).resolve()),metadata_generator_sha256=sha(__file__),final_source_diff=str(DF),final_source_diff_sha256=sha(DF))
p['command']=op['command'][:10]+[x for m in mods for x in ['-norec','ConLeche.'+m]]
p.update(kernel_log='verification/logs/'+S+'-native-kernel-attempt1.log',audit_receipt=str(L/(S+'-native-kernel-attempt1-receipt.json')),stdoutstderr=str(L/(S+'-native-kernel-attempt1-stdoutstderr.log')),audited_objects_output=str(L/(S+'-native-kernel-attempt1-objects.json')),expected_checkpoint='verification/logs/'+S+'-closure-checkpoint.json')
for q in [R/p['kernel_log'],Path(p['audit_receipt']),Path(p['stdoutstderr']),Path(p['audited_objects_output']),R/p['expected_checkpoint']]:assert not q.exists(),q
evidence=set(q for q in L.glob(S+'-*') if q.is_file() and q not in [P,H])
evidence.update(Path(q) for q in first['original_source_packets'])
evidence.update(L/q for q in ['rocq-parallel-signal-wait-value-source-proposal-v1.json','rocq-parallel-signal-wait-value-source-v1.v'])
p['evidence_files']={str(q.relative_to(R)):sha(q) for q in sorted(evidence)}
p['kernel_invocation']=[p['python_executable']['path'],str(H),'--audit'];p['review_invocation']=[p['python_executable']['path'],str(H),'--review-only']
save(P,p)
print(json.dumps({'proposal_sha256':sha(P),'helper_sha256':sha(H),'source_plan_sha256':sha(SP),'evidence_files':len(p['evidence_files']),'new_objects':objects,'firstcheck_records':records},indent=2))
