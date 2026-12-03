"""Freeze exact successful typed-reply pairs and original-monitor audit proposal. No proof action."""
from pathlib import Path
import json,hashlib,re,difflib,ast,copy
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native';S='rocq-parallel-selected-record-call'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def save(p,x):
 assert not p.exists(),p
 p.write_text(json.dumps(x,indent=2)+'\n' if isinstance(x,dict)else x)
OP=L/'rocq-parallel-concrete-record-native-audit-proposal-v1.json';OH=L/'rocq-parallel-concrete-record-native-kernel-v1.py';op=load(OP)
assert sha(OP)=='95d41e5d71bffc16c9234dda2468b1d114bc0c110c1c9a5217b6205dac1e7f9b'
assert sha(OH)=='fd93c4f081cc2a6b316559f740cb83949705a2b8e04c03b259e3bfd413d8dbac'
C=L/'rocq-parallel-concrete-record-closure-checkpoint.json';c=load(C);assert sha(C)=='82c6719b8426d9deab5699a48d2fef1d61a21447dea1d390d5868e773efa9d9d'
original_path=L/(S+'-source-proposal-v1.json');baseline_path=L/(S+'-source-proposal-v2.json');first=load(original_path);baseline=load(baseline_path)
mods=first['new_source_order'];assert mods==['SourcePromiseRecordReplyShape','SourcePromiseSelectedRecordCall']
receipt=L/(S+'-firstcheck-attempt3-checkpoint.json');f=load(receipt);assert f['helper_exit_code']==0 and f['helper_exited_and_reaped'] and f['passed_modules']==mods
sources=copy.deepcopy(baseline['sources']);objects={};records={};snapshot=N/'main4432-successful-firstcheck-pairs';assert not snapshot.exists();snapshot.mkdir()
for name in mods:
 source=R/'rocq'/(name+'.v');archive=L/(S+'-attempt3-'+name+'.v')
 pair={'source_sha256':f['outputs'][name]['.v'],'object_sha256':f['outputs'][name]['.vo']};objects[name]=pair
 assert sha(source)==sha(archive)==pair['source_sha256']
 sources[name].update(sha256=sha(source),source_text=source.read_text(),immutable_archive=str(archive),archive_sha256=sha(archive))
 for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:
  q=N/'build'/(name+ext);assert sha(q)==pair[key];(snapshot/q.name).write_bytes(q.read_bytes())
 log=L/(S+'-firstcheck-attempt3.log');stdout=L/(S+'-firstcheck-attempt3-stdoutstderr.log')
 assert sha(log)==f['log_sha256']
 m=re.search(r'^BUILD '+re.escape(name)+r'\n(?:(?!^BUILD ).)*?^EXIT 0 seconds ([0-9.]+) peakKiB (\d+) native_min_free_percentage (\d+)$',log.read_text(),re.M|re.S);assert m
 records[name]={'receipt':str(receipt),'receipt_sha256':sha(receipt),'log':str(log),'log_sha256':sha(log),'stdoutstderr':str(stdout),'stdoutstderr_sha256':sha(stdout),'overall_helper_exit_code':0,'module_compiler_exit_code':0,'module_seconds':float(m[1]),'module_peak_rss_kib':int(m[2]),'module_minimum_memory_free_percentage':int(m[3])}
SP=L/(S+'-final-source-binding-v1.json')
sp={'status':'both_local_firstchecks_passed_independent_kernel_pending','new_source_order':mods,'sources':sources,'original_binding':str(original_path),'original_binding_sha256':sha(original_path),'statement_baseline_binding':str(baseline_path),'statement_baseline_binding_sha256':sha(baseline_path),'accepted_direct_provider_tables':baseline['exact_provider_tables'],'new_source_dependencies':baseline['fresh_dependency_order'],'literal_upstream_excerpts':baseline['literal_upstream_excerpts'],'explicit_remaining_boundaries':baseline['remaining_obligations'][1:],'exact_corrections':['Eight Selected.Step applications lose the four unused Section parameters in preserved source proposal v2; no accepted provider changed.','Only invoked_kind and foreign_action Proof/Qed bodies in ReplyShape change after v2: explicit nested option_map premises align direct invoke with legacy aliases. All definitions, imports and theorem statements remain byte-identical to v2.','SelectedRecordCall is byte-identical to source proposal v2; all its seven proofs passed without further edits.'],'historical_status_note':'Original source packets say uncompiled; that statement is historical. Both complete modules passed local firstchecks at attempt3, but independent kernel acceptance is pending.','continuation_proposal':str(L/(S+'-continuation-proposal-v2.json')),'continuation_proposal_sha256':sha(L/(S+'-continuation-proposal-v2.json')),'continuation_helper':str(L/(S+'-continuation-v2.py')),'continuation_helper_sha256':sha(L/(S+'-continuation-v2.py'))}
save(SP,sp)
DF=L/(S+'-final-source-diff-v1.diff');save(DF,''.join(''.join(difflib.unified_diff(first['sources'][name]['source_text'].splitlines(True),sources[name]['source_text'].splitlines(True),fromfile='original-v1/'+name+'.v',tofile='local-pass/'+name+'.v'))for name in mods))
PF=L/(S+'-final-proof-only-diff-v1.diff');save(PF,''.join(''.join(difflib.unified_diff(baseline['sources'][name]['source_text'].splitlines(True),sources[name]['source_text'].splitlines(True),fromfile='statement-baseline-v2/'+name+'.v',tofile='local-pass/'+name+'.v'))for name in mods))
summary={'status':'both_local_firstchecks_passed_no_independent_kernel_yet','new_objects':objects,'records':records,'corrections':sp['exact_corrections'],'final_diff':str(DF),'final_diff_sha256':sha(DF),'proof_only_diff':str(PF),'proof_only_diff_sha256':sha(PF),'all_three_attempts_preserved':True,'bounded_attempts_used_total':3,'bounded_attempts_maximum_total':6,'attempts4_through6_not_run':True,'guards_unchanged':True,'historical_status_note':sp['historical_status_note']};save(L/(S+'-local-firstcheck-summary-v1.json'),summary)
P=L/(S+'-native-audit-proposal-v1.json');H=L/(S+'-native-kernel-v1.py')
helper=OH.read_text().replace(str(OP),str(P)).replace('4430','4432').replace('4428','4430').replace("['SourcePromiseConcreteRecordStep', 'SourcePromiseSelectedRecordInstructions']",repr(mods));ast.parse(helper);save(H,helper)
p={k:op[k]for k in ['native_provenance','native_provenance_sha256','native_checker','python_executable','native_environment','inherited_relevant_variables_expected','guards','actual_free_kib_admission_floor','fully_recursive_audited_module_count','final_recursive_audit_required','full_port_complete','registration_mutation','compiler_or_kernel_launched']}
p.update(status='prepared4432_two_target_kernel_audit_not_run',prior_checkpoint=str(C.relative_to(R)),prior_checkpoint_sha256=sha(C),prior_module_count=4430,module_count=4432,new_modules=mods,new_objects=objects,successful_source_object_snapshot=str(snapshot),firstcheck_records=records,firstcheck_evidence_kind='Both targets passed in attempt3; attempts1 and2 failed ordinarily in ReplyShape, with no prior passed module. No kernel result yet.',source_plan=str(SP.relative_to(R)),source_plan_sha256=sha(SP),helper=str(H),helper_sha256=sha(H),predecessor_helper=str(OH),predecessor_helper_sha256=sha(OH),predecessor_proposal=str(OP),predecessor_proposal_sha256=sha(OP),scope='Actual invocation and physical reference ticks establish typed reply shape. A finite selected-record PC interval derives the old typed RecordCall trace and decoded answer; worker Claim is derived only for its exact scheduled record-only lift. Actual outer worker/Main PC entry/return, mixed-driver observational projection, initialized global execution, native identities and termination remain open.',explicit_remaining_boundaries=sp['explicit_remaining_boundaries'],historical_status_note=sp['historical_status_note'],metadata_generator=str(Path(__file__).resolve()),metadata_generator_sha256=sha(__file__),final_source_diff=str(DF),final_source_diff_sha256=sha(DF),proof_only_diff=str(PF),proof_only_diff_sha256=sha(PF))
p['command']=op['command'][:10]+[x for m in mods for x in ['-norec','ConLeche.'+m]]
p.update(kernel_log='verification/logs/'+S+'-native-kernel-attempt1.log',audit_receipt=str(L/(S+'-native-kernel-attempt1-receipt.json')),stdoutstderr=str(L/(S+'-native-kernel-attempt1-stdoutstderr.log')),audited_objects_output=str(L/(S+'-native-kernel-attempt1-objects.json')),expected_checkpoint='verification/logs/'+S+'-closure-checkpoint.json')
for q in [R/p['kernel_log'],Path(p['audit_receipt']),Path(p['stdoutstderr']),Path(p['audited_objects_output']),R/p['expected_checkpoint']]:assert not q.exists(),q
evidence=set(q for q in L.glob(S+'-*')if q.is_file()and q not in [P,H]);p['evidence_files']={str(q.relative_to(R)):sha(q)for q in sorted(evidence)}
p['kernel_invocation']=[p['python_executable']['path'],str(H),'--audit'];p['review_invocation']=[p['python_executable']['path'],str(H),'--review-only'];save(P,p)
print(json.dumps({'proposal_sha256':sha(P),'helper_sha256':sha(H),'source_plan_sha256':sha(SP),'final_source_diff_sha256':sha(DF),'proof_only_diff_sha256':sha(PF),'evidence_files':len(p['evidence_files']),'new_objects':objects,'firstcheck_records':records},indent=2))
