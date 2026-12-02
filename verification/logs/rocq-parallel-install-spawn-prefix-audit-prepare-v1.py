from pathlib import Path
import json,hashlib,ast,shutil,re,sys,os
W=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight');R=W/'port';L=R/'verification/logs';N=W/'.proof-native';B=N/'build'
stem='rocq-parallel-install-spawn-prefix'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def load(p):return json.loads(Path(p).read_text())
def put(p,v):
 p=Path(p);assert not p.exists(),p;p.write_text(json.dumps(v,indent=2)+'\n')
prior_path=L/'rocq-parallel-post-commit-closure-checkpoint.json';prior=load(prior_path)
assert sha(prior_path)=='b718a160f357edcee84e03e0bc3f3c0427d4984d1950b8839693347fb828b8cd'
assert prior['module_count']==len(prior['objects'])==4418 and prior['assumption_categories']=='all four empty'
oldproposal=L/'rocq-parallel-post-commit-native-audit-proposal.json';old=load(oldproposal)
oldhelper=Path('/tmp/conleche-main4418-native-kernel.py');assert sha(oldhelper)=='5f2deb79df85e952e5998b3bc5b5a745deaa287b4d8a49a5675d375ca61c7b89'
oldcopy=L/(stem+'-prior4418-kernel-helper.py');assert not oldcopy.exists();shutil.copyfile(oldhelper,oldcopy)
cp=L/(stem+'-firstcheck-attempt3-checkpoint.json');c=load(cp);assert sha(cp)=='c1d35cd33691cc98f4c82293411aefd4d56799382b462f649ce3f6d1158f77d1'
assert c['helper_exit_code']==0 and c['helper_exited_and_reaped']
mods=c['passed_modules'];assert mods==['SourceParallelInstallTaskOrigins','SourceParallelInstallSpawnPrefix']
snap=N/'main4420-successful-firstcheck-pairs';assert not snap.exists();snap.mkdir()
objects={}
for name in mods:
 objects[name]={'source_sha256':c['outputs'][name]['.v'],'object_sha256':c['outputs'][name]['.vo']}
 for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:
  assert sha(B/(name+ext))==objects[name][key];shutil.copyfile(B/(name+ext),snap/(name+ext))
 assert sha(R/'rocq'/(name+'.v'))==objects[name]['source_sha256']
order=list(prior['objects'])+mods
sources={'rocq/'+name+'.v':row['source_sha256'] for name,row in {**prior['objects'],**objects}.items()}
reg=N/'main4420-proposed-registration';assert not reg.exists();reg.mkdir()
original_reg={k:sha(R/k)for k in ['rocq/verify.sh','rocq/_CoqProject']}
assert original_reg=={k:prior['files'][k]for k in original_reg}
s=(R/'rocq/verify.sh').read_text();needle='coqc -R . ConLeche SourceParallelPostCommitProgramFoundation.v\n';assert s.count(needle)==1
s=s.replace(needle,needle+''.join('coqc -R . ConLeche '+name+'.v\n'for name in mods))
needle='  ConLeche.SourceParallelPostCommitProgramFoundation\n';assert s.count(needle)==1
s=s.replace(needle,needle.rstrip('\n')+' \\\n'+''.join('  ConLeche.'+name+(' \\\n'if i<len(mods)-1 else'\n')for i,name in enumerate(mods)))
(reg/'verify.sh').write_text(s)
s=(R/'rocq/_CoqProject').read_text();s=s.rstrip()+'\n'+''.join(name+'.v\n'for name in mods)+'\n';(reg/'_CoqProject').write_text(s)
proposed_reg={k:sha(reg/Path(k).name)for k in original_reg}
frozen={**sources,**proposed_reg}
evidence={str(p.relative_to(R)):sha(p)for p in sorted(L.glob(stem+'-*'))if p.is_file()}
# Preserve exact old kernel audit evidence and execution provenance, without any Git command.
for p in [oldproposal,L/'rocq-parallel-post-commit-native-kernel-receipt.json',prior_path,R/'verification/compile_rocq_native_increment_strict.py',R/'verification/emit_rocq_usage.py',R/'verification/emit_rocq_nat_pins.py']:
 evidence[str(p.relative_to(R))]=sha(p)
setup={}
values={'new':mods,'order':order,'frozen':frozen,'native-new-objects':objects,'prior-verified':{'checkpoint':str(prior_path.relative_to(R)),'checkpoint_sha256':sha(prior_path),'saved_commit_reported_by_root':'7fb70c94','saved_commit_read_not_performed':'No Git action authorized for preparation; exact accepted checkpoint and source/object hashes are verified. Root may independently confirm saved commit.'},'firstcheck-evidence':c,'extra':evidence,'registration-original':original_reg,'registration-proposed':proposed_reg}
for key,v in values.items():
 p=N/('main4420-'+key+'.json');put(p,v);setup[str(p)]=sha(p)
source_plan=L/(stem+'-source-proposal-v3.json');source_review=L/(stem+'-independent-source-review-v3.json');sp=load(source_plan);sr=load(source_review)
readiness=L/(stem+'-readiness-v1.json');ready=load(readiness)
P=L/(stem+'-native-audit-proposal-v1.json');H=L/(stem+'-native-kernel-v1.py')
proposal={'status':'prepared_two_target_native_kernel_audit_not_run','full_port_complete':False,'module_count':4420,'prior_module_count':4418,'new_module_count':2,'new_modules':mods,'prior_checkpoint':str(prior_path.relative_to(R)),'prior_checkpoint_sha256':sha(prior_path),'prior_saved_commit_reported_by_root':'7fb70c94','prior_saved_commit_read_not_performed':True,'source_plan':str(source_plan.relative_to(R)),'source_plan_sha256':sha(source_plan),'independent_source_review':str(source_review.relative_to(R)),'independent_source_review_sha256':sha(source_review),'successful_source_object_snapshot':str(snap),'new_objects':objects,'source_files':sources,'new_dependency_order':mods,'proposed_registration_directory':str(reg),'original_registration_files':original_reg,'proposed_registration_files':proposed_reg,'firstcheck_checkpoint':str(cp.relative_to(R)),'firstcheck_checkpoint_sha256':sha(cp),'firstcheck_log':str(L/(stem+'-firstcheck-attempt3.log')),'firstcheck_log_sha256':sha(L/(stem+'-firstcheck-attempt3.log')),'firstcheck_successes':{'SourceParallelInstallTaskOrigins':{'seconds':3.10,'peak_rss_kib':165808,'minimum_memory_free_percentage':82},'SourceParallelInstallSpawnPrefix':{'seconds':18.02,'peak_rss_kib':9303712,'minimum_memory_free_percentage':82}},'compilation_evidence_kind':'Two successful firstcheck source/object pairs from attempt3; no additional controlled rebuild; attempts1/2 ordinary proof failures preserved.','preserved_failure_archives':{str(L/(stem+'-firstcheck-attempt'+str(i)+'-failure-archive.json')):sha(L/(stem+'-firstcheck-attempt'+str(i)+'-failure-archive.json'))for i in [1,2]},'evidence_files':evidence,'native_provenance':old['native_provenance'],'native_provenance_sha256':old['native_provenance_sha256'],'native_checker':old['native_checker'],'native_environment':old['native_environment'],'inherited_relevant_variables_expected':ready['inherited_relevant_variables_observed'],'python_executable':{'path':sys.executable,'sha256':sha(sys.executable)},'command':old['command'][:12]+[x for name in mods for x in ['-norec','ConLeche.'+name]],'guards':old['guards'],'actual_free_kib_admission_floor':None,'kernel_log':'verification/logs/'+stem+'-native-kernel-attempt1.log','audit_receipt':str(L/(stem+'-native-kernel-attempt1-receipt.json')),'audited_objects_output':str(N/'main4420-audited-new-objects.json'),'stdoutstderr':str(L/(stem+'-native-kernel-attempt1-stdoutstderr.log')),'expected_checkpoint':'verification/logs/'+stem+'-closure-checkpoint.json','fully_recursive_audited_module_count':prior['fully_recursive_audited_module_count'],'final_recursive_audit_required':True,'scope':'Conditional task-origin and ordered spawn/drain/four-zero-counter prefix invariants composed with existing postcommit program execution. Exact4418 audited dependencies reused for two new targets; target-only audit is not final full recursive audit or end-to-end native correctness.','explicit_remaining_boundaries':sp['explicit_remaining_boundaries'],'source_fidelity_refinements':['Drain registration carries the complete typed-reference tick trace but the prefix admits shared-runtime interleavings only between its macro steps; primitive interleavings within the tick trace require further refinement.','The four-zero reference state is a value-level model, not native allocation/address freshness.','The common sharedId is a descriptor, not a proved native shared-object identity.','Background worker PC selection, noMark worker-path refinement, actual task result storage/completion/termination, and Main drain-reference transport remain open.'],'setup_metadata':setup,'predecessor_helpers':{str(oldcopy):sha(oldcopy)},'predecessor_monitor_source':str(oldcopy),'predecessor_audit_proposal':str(oldproposal),'predecessor_audit_proposal_sha256':sha(oldproposal),'helper':str(H),'metadata_setup_helper':'/tmp/conleche-prepare-spawn-prefix-audit-v1.py','metadata_setup_helper_sha256':sha(__file__),'no_compiler_checker_or_docker_export_launched':True,'accepted_registration_mutation_before_audit':False,'automatic_docker_export_removed':True}
# Build from the exact accepted previous helper; retain its monitoring try/finally AST unchanged.
s=oldhelper.read_text().replace("proposal_path=n/'main4418-native-audit-proposal.json'",'proposal_path=Path('+repr(str(P))+')')
s=s.replace('main4418-','main4420-').replace('MAIN4418','MAIN4420')
s=s.replace('assert len(mods)==8 and len(order)==4418 and len(frozen)==4420','assert len(mods)==2 and len(order)==4420 and len(frozen)==4422')
s=s.replace("previous['module_count']==len(previous['objects'])==4410","previous['module_count']==len(previous['objects'])==4418")
s=s.replace("assert subprocess.check_output(['git','show',prior['saved_commit']+':'+prior['checkpoint']],cwd=r)==(r/prior['checkpoint']).read_bytes()", "# Root reported the saved4418 commit. Revalidate its exact accepted checkpoint without Git action.\nassert prior['checkpoint_sha256']==proposal['prior_checkpoint_sha256']")
s=s.replace('len(all_objects)==4418','len(all_objects)==4420')
s=s.replace("for p,h in {**previous.get('transcription_files',{}),**proposal['source_files'],**extra}.items()", "for p,h in {**previous.get('transcription_files',{}),**previous['files'],**proposal['source_files'],**extra}.items()")
s=s.replace('assert len(mods)==2',"assert sha(sys.executable)==proposal['python_executable']['sha256']\nfor key,value in proposal['inherited_relevant_variables_expected'].items():assert os.environ.get(key)==value,(key,os.environ.get(key),value)\nassert len(mods)==2")
s=s.replace("assert proposal['final_recursive_audit_required'] and not proposal['full_port_complete']", "assert proposal['final_recursive_audit_required'] and not proposal['full_port_complete']\nassert proposal['fully_recursive_audited_module_count']==previous['fully_recursive_audited_module_count']==3299\nfirstcheck=json.loads((r/proposal['firstcheck_checkpoint']).read_text())\nassert sha(r/proposal['firstcheck_checkpoint'])==proposal['firstcheck_checkpoint_sha256']\nassert firstcheck['helper_exit_code']==0 and firstcheck['helper_exited_and_reaped'] and firstcheck['passed_modules']==mods\nassert firstcheck['guard_policy']=={'per_compiler_seconds':300,'compiler_rss_kib':12582912,'system_memory_free_percentage_floor':20,'actual_free_kib_admission_floor':None,'OCAMLRUNPARAM':'o=1'}\nfor name,pair in objects.items():\n assert firstcheck['outputs'][name]=={'.v':pair['source_sha256'],'.vo':pair['object_sha256']}\nassert proposal['actual_free_kib_admission_floor'] is None")
s=s.replace('MAIN4420_METADATA_ONLY_PASS:4410 exact prior pairs+8 preserved new pairs;4420 proposed inputs;703 libraries;3705 runtime; no compiler or checker launched','MAIN4420_METADATA_ONLY_PASS:4418 exact prior pairs+2 preserved new pairs;4422 proposed inputs;703 libraries;3705 runtime; no compiler or checker launched')
s=s.replace('All4420 proposed source/registration inputs, preserved firstcheck evidence,4418 source/object pairs','All4422 proposed source/registration inputs, preserved firstcheck evidence,4420 source/object pairs')
s=s.replace('exact4410 previously audited dependencies reused; all8 new targets checked.','exact4418 previously audited dependencies reused; both2 new targets checked.')
s=s.replace('all8_new_targets_independently_kernel_checked_exact4410_audited_dependencies','both2_new_targets_independently_kernel_checked_exact4418_audited_dependencies')
s=s.replace("assert not log.exists() and not Path(proposal['audit_receipt']).exists()", "assert not log.exists() and not Path(proposal['audit_receipt']).exists() and not Path(proposal['audited_objects_output']).exists()")
s=s.replace("(n/'main4420-audited-new-objects.json').write_text", "Path(proposal['audited_objects_output']).write_text")
assert "'git'" not in s and '4410'not in s and 'all8'not in s
assert not H.exists();H.write_text(s)
monitor=lambda text:ast.dump(next(node for node in ast.walk(ast.parse(text))if isinstance(node,ast.Try)and node.finalbody and any(isinstance(x,ast.While)for x in node.body)),include_attributes=False)
assert monitor(s)==monitor(oldhelper.read_text());proposal['predecessor_monitor_try_finally_ast_exact']=True
proposal['helper_sha256']=sha(H)
proposal['kernel_invocation']=[sys.executable,str(H),'--audit'];proposal['review_invocation']=[sys.executable,str(H),'--review-only']
put(P,proposal)
print(json.dumps({'proposal':str(P),'proposal_sha256':sha(P),'helper':str(H),'helper_sha256':sha(H),'new_pairs':objects,'metadata_files':len(setup),'evidence_files':len(evidence),'monitor_ast_exact':True,'audit_unlaunched':True},indent=2))
