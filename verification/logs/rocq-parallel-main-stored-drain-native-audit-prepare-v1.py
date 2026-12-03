"""Metadata-only construction of one two-target audit proposal; never runs a compiler/checker."""
from pathlib import Path
import hashlib,json,re,difflib,ast
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native';S='rocq-parallel-main-stored-drain'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(p,value):
 assert not p.exists(),p
 p.write_text(json.dumps(value,indent=2)+'\n'if isinstance(value,dict)else value)
oldP=L/'rocq-parallel-worker-task-storage-native-audit-proposal-v1.json';oldH=L/'rocq-parallel-worker-task-storage-native-kernel-v1.py';op=json.loads(oldP.read_text())
assert sha(oldP)=='d1550ce5a6eca9ea898ff0d86eb841b34eb5adbfaff22bd08c3a8246376103f0'and sha(oldH)=='a969167291935238b1b8d076ef0a93e357fdff2c5b8dd5ed9074f4da2cd1878f'
C=L/'rocq-parallel-worker-task-storage-closure-checkpoint.json';c=json.loads(C.read_text());assert sha(C)=='6bbe9c7344b8feba7deae062e2daa1f27c4d9dcc874c7f8006eb7b1088bdbc0a'
SP=L/(S+'-source-proposal-v3.json');sp=json.loads(SP.read_text());orig=json.loads((L/(S+'-source-proposal-v1.json')).read_text());mods=sp['new_source_order'];assert mods==['SourceTypedRefReadOnlyValue','SourceParallelMainStoredDrain']
records={};objects={};snapshot=N/'main4424-successful-firstcheck-pairs';assert not snapshot.exists();snapshot.mkdir()
for name,attempt in zip(mods,[2,3]):
 receipt=L/(S+f'-firstcheck-attempt{attempt}-checkpoint.json');f=json.loads(receipt.read_text());log=L/(S+f'-firstcheck-attempt{attempt}.log');stdout=L/(S+f'-firstcheck-attempt{attempt}-stdoutstderr.log')
 assert f['helper_exited_and_reaped']and name in f['passed_modules']
 assert f['helper_exit_code']==(1 if attempt==2 else 0)
 pair={'source_sha256':f['outputs'][name]['.v'],'object_sha256':f['outputs'][name]['.vo']};objects[name]=pair
 for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:
  source=N/'build'/(name+ext);assert sha(source)==pair[key];(snapshot/source.name).write_bytes(source.read_bytes())
 assert sha(R/'rocq'/(name+'.v'))==pair['source_sha256']==sp['sources'][name]['sha256']
 match=re.search(r'^BUILD '+re.escape(name)+r'\n(?:(?!^BUILD ).)*?^EXIT 0 seconds ([0-9.]+) peakKiB (\d+) native_min_free_percentage (\d+)$',log.read_text(),re.M|re.S);assert match
 records[name]={'receipt':str(receipt),'receipt_sha256':sha(receipt),'log':str(log),'log_sha256':sha(log),'stdoutstderr':str(stdout),'stdoutstderr_sha256':sha(stdout),'overall_helper_exit_code':f['helper_exit_code'],'module_compiler_exit_code':0,'module_seconds':float(match[1]),'module_peak_rss_kib':int(match[2]),'module_minimum_memory_free_percentage':int(match[3])}
finaldiff=''.join(''.join(difflib.unified_diff(orig['sources'][name]['source_text'].splitlines(True),sp['sources'][name]['source_text'].splitlines(True),fromfile='frozen-v1/'+name+'.v',tofile='locally-passed/'+name+'.v'))for name in mods)
DF=L/(S+'-final-local-proof-import-diff-v1.diff');save(DF,finaldiff)
summary={'status':'both_local_firstchecks_passed_no_independent_kernel_yet','new_objects':objects,'records':records,'frozen_statements_and_definitions_unchanged':True,'exact_changes':['Two explicit W.invoked argument instantiations in one/fresh_get proof bodies','Singleton Stdlib Arith.PeanoNat import in MainStoredDrain; no other Main bytes changed'],'final_diff':str(DF),'final_diff_sha256':sha(DF),'all_three_attempts_preserved':True,'readonly_pair_reused_not_rebuilt':True,'guard_changes':False,'source_status_correction':'The original source packet and review said uncompiled; that is historical. Both complete modules now locally compile, but neither is independently kernel accepted.'}
save(L/(S+'-local-firstcheck-summary-v1.json'),summary)
P=L/(S+'-native-audit-proposal-v1.json');H=L/(S+'-native-kernel-v1.py')
helper=oldH.read_text().replace(str(oldP),str(P)).replace('4422','4424').replace('4420','4422').replace("['SourceParallelWorkerTaskStore','SourceParallelStoredTaskEffects']",repr(mods))
ast.parse(helper);save(H,helper)
p={k:op[k]for k in ['native_provenance','native_provenance_sha256','native_checker','python_executable','native_environment','inherited_relevant_variables_expected','guards','actual_free_kib_admission_floor','fully_recursive_audited_module_count','final_recursive_audit_required','full_port_complete','registration_mutation','compiler_or_kernel_launched']}
p.update(status='prepared4424_two_target_kernel_audit_not_run',prior_checkpoint=str(C.relative_to(R)),prior_checkpoint_sha256=sha(C),prior_module_count=4422,module_count=4424,new_modules=mods,new_objects=objects,successful_source_object_snapshot=str(snapshot),firstcheck_records=records,firstcheck_evidence_kind='ReadOnlyValue passed attempt2 after exact two proof-only argument instantiations; Main failed for missing mod notation. ReadOnly pair reused unchanged, Main passed one-target attempt3 after a singleton import. These are local passes, not independent kernel acceptance.',source_plan=str(SP.relative_to(R)),source_plan_sha256=sha(SP),helper=str(H),helper_sha256=sha(H),predecessor_helper=str(oldH),predecessor_helper_sha256=sha(oldH),predecessor_proposal=str(oldP),predecessor_proposal_sha256=sha(oldP),scope='Typed reader-only value preservation and Main drain registration/get/stored-task connection. Main.finish remains a constructed successful-flush erasure witness, not a derived full driver trace. No complete driver frame, native ref/task identity, taskBefore/native-heap transport, primitive concurrency, marked installation, IO-error worker production or termination result.',explicit_remaining_boundaries=sp['explicit_remaining_boundaries'][1:],historical_status_note=summary['source_status_correction'],metadata_generator=str(Path(__file__).resolve()),metadata_generator_sha256=sha(__file__),final_source_diff=str(DF),final_source_diff_sha256=sha(DF))
p['command']=op['command'][:10]+[x for m in mods for x in ['-norec','ConLeche.'+m]]
p.update(kernel_log='verification/logs/'+S+'-native-kernel-attempt1.log',audit_receipt=str(L/(S+'-native-kernel-attempt1-receipt.json')),stdoutstderr=str(L/(S+'-native-kernel-attempt1-stdoutstderr.log')),audited_objects_output=str(L/(S+'-native-kernel-attempt1-objects.json')),expected_checkpoint='verification/logs/'+S+'-closure-checkpoint.json')
for q in [R/p['kernel_log'],Path(p['audit_receipt']),Path(p['stdoutstderr']),Path(p['audited_objects_output']),R/p['expected_checkpoint']]:assert not q.exists(),q
p['evidence_files']={str(q.relative_to(R)):sha(q)for q in sorted(L.glob(S+'-*'))if q.is_file()and q not in [P,H,Path(__file__).resolve()]}
p['evidence_files'][str(Path(__file__).resolve().relative_to(R))]=sha(__file__)
p['kernel_invocation']=[p['python_executable']['path'],str(H),'--audit'];p['review_invocation']=[p['python_executable']['path'],str(H),'--review-only']
save(P,p);print(json.dumps({'proposal_sha256':sha(P),'helper_sha256':sha(H),'evidence_files':len(p['evidence_files']),'new_objects':objects,'firstcheck_records':records,'generator_sha256':sha(__file__)},indent=2))
