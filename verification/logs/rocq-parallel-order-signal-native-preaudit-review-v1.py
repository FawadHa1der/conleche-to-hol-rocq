"""Read-only source/artifact/monitor admission. Never starts a compiler or kernel."""
from pathlib import Path
import argparse,ast,hashlib,json,re,subprocess,sys,os,difflib
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native';S='rocq-parallel-order-signal'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def monitor(s):return next(x for x in ast.walk(ast.parse(s)) if isinstance(x,ast.Try) and x.finalbody and any(isinstance(z,ast.While) for z in x.body))
dump=lambda x:ast.dump(x,include_attributes=False)
a=argparse.ArgumentParser();a.add_argument('--output',required=True);a=a.parse_args();out=Path(a.output);assert not out.exists()
P=L/(S+'-native-audit-proposal-v1.json');assert sha(P)=='2acfd3db108afff72fb8bdaf0b2e69efee3dff884a009b8917d721d7479b3b72';p=load(P)
H=Path(p['helper']);assert sha(H)==p['helper_sha256']=='e724193abb2d8f9c89fe05573bde5c58ec66eb79fbde78ca45e6299309d50679'
old=Path(p['predecessor_helper']);assert sha(old)==p['predecessor_helper_sha256']=='2980aa433550c63e382d1a0846a34c8f9c1ca211ed4dfc901b5d091eba6cc970'
OP=Path(p['predecessor_proposal']);assert sha(OP)==p['predecessor_proposal_sha256']=='e83d69fb7d9be1c87306ee3a179eac8d778e081e408b36556b56249408c18f81';op=load(OP)
mods=['SourceParallelSpawnTaskOrder','SourceParallelSignalWaitValue'];assert p['new_modules']==list(p['new_objects'])==mods
assert H.read_text()==old.read_text().replace(str(OP),str(P)).replace('4424','4428').replace('4422','4426').replace("['SourceTypedRefReadOnlyValue', 'SourceParallelMainStoredDrain']",repr(mods))
assert dump(monitor(H.read_text()))==dump(monitor(old.read_text()))
assert p['module_count']==4428 and p['prior_module_count']==4426
C=R/p['prior_checkpoint'];assert sha(C)==p['prior_checkpoint_sha256']=='b2d07312d4895a444c3da422f9f9cb487ea61389ea13700347283a819c6147fd';c=load(C)
assert c['module_count']==len(c['objects'])==4426 and c['assumption_categories']=='all four empty'
assert c['final_recursive_audit_required'] and p['final_recursive_audit_required'] and c['fully_recursive_audited_module_count']==p['fully_recursive_audited_module_count']==3299
assert p['guards']==op['guards']==dict(seconds=600,rss_kib=12582912,host_memory_free_percentage_floor=20,sampling_seconds=0.5)
assert p['native_environment']==op['native_environment'] and p['native_environment']['OCAMLRUNPARAM']=='o=20' and p['actual_free_kib_admission_floor'] is None
assert p['command']==op['command'][:10]+[x for m in mods for x in ['-norec','ConLeche.'+m]]
assert p['kernel_invocation']==[p['python_executable']['path'],str(H),'--audit'] and p['review_invocation']==[p['python_executable']['path'],str(H),'--review-only']
assert sha(sys.executable)==p['python_executable']['sha256']
for key,value in p['inherited_relevant_variables_expected'].items():assert os.environ.get(key)==value,key
assert not p['registration_mutation'] and not p['compiler_or_kernel_launched'] and not p['full_port_complete']
assert len(p['evidence_files'])==42
for path,h in p['evidence_files'].items():assert sha(R/path)==h,path
SP=R/p['source_plan'];assert sha(SP)==p['source_plan_sha256']=='019fa6a7f923602388fc49b43b51186b69ba1b3a17e22edab70514b087d94a9c';sp=load(SP)
assert p['explicit_remaining_boundaries']==sp['explicit_remaining_boundaries']
assert p['historical_status_note']==sp['historical_status_note'] and 'independent kernel acceptance is still pending' in p['historical_status_note']
assert sha(sp['root_final_source_review'])==sp['root_final_source_review_sha256']=='b3b19e5320fffd381cf9f3bfcf74e3e8fcfa8f3ae822ce09b04161deb8a3d13c'
first=load(sp['original_binding']);last=load(sp['final_signal_binding'])
assert sha(sp['original_binding'])==sp['original_binding_sha256']=='27d028ba607792a07fce7263390d40548dffd045c01272a2fd1db32fd3cc5b8c'
assert sha(sp['final_signal_binding'])==sp['final_signal_binding_sha256']=='2aa134882be02daac0171c81a74419f70fe4cebccdf765e83148f987856b5ec1'
assert sp['sources']=={mods[0]:first['sources'][mods[0]],mods[1]:last['sources'][mods[1]]}
assert sp['accepted_direct_provider_tables']==first['accepted_direct_provider_tables']
expected_receipts={mods[0]:'cc802b0c740c2b833a8d547616fbce2f7671a181fe152e214f62d32f9a46ba52',mods[1]:'2d428eb0f17f8fac6cfc5f026ec563d95bd7f9a0c90303d68130caf0a679627c'}
allpairs={**c['objects'],**p['new_objects']};assert len(allpairs)==4428 and not set(mods)&set(c['objects'])
for name,row in p['firstcheck_records'].items():
 assert sha(row['receipt'])==row['receipt_sha256']==expected_receipts[name];f=load(row['receipt'])
 assert f['helper_exited_and_reaped'] and f['passed_modules']==[name] and f['helper_exit_code']==row['overall_helper_exit_code']==(1 if name==mods[0] else 0)
 assert row['module_compiler_exit_code']==0 and f['outputs'][name]=={'.v':p['new_objects'][name]['source_sha256'],'.vo':p['new_objects'][name]['object_sha256']}
 assert row['module_peak_rss_kib']<=12582912 and row['module_seconds']<=300 and row['module_minimum_memory_free_percentage']>=20
for attempt in [1,2,3]:
 f=load(L/(S+f'-firstcheck-attempt{attempt}-checkpoint.json'));assert f['helper_exited_and_reaped'] and f['helper_exit_code']==(0 if attempt==3 else 1)
 text=(L/(S+f'-firstcheck-attempt{attempt}.log')).read_text();assert 'RESOURCE STOP' not in text and 'MONITOR ERROR' not in text
 if attempt==2:assert f['passed_modules']==[]
 if attempt in [2,3]:assert f['retained_local_pairs_verified'][mods[0]]==p['new_objects'][mods[0]]
for name,pair in load(p['firstcheck_records'][mods[1]]['receipt'])['retained_local_pairs_verified'].items():
 for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(N/'build'/(name+ext))==pair[key]
assert (L/(S+'-attempt1-'+mods[0]+'.v')).read_text()==sp['sources'][mods[0]]['source_text']
original=first['sources'][mods[1]]['source_text'];corrected=original
for ctor,count in [('Step',2),('Runs',2)]:
 old_application='S.'+ctor+' mode fuel pins ds hash parts base gate jobs owner key';assert corrected.count(old_application)==count
 corrected=corrected.replace(old_application,'S.'+ctor+' owner key')
assert hashlib.sha256(corrected.encode()).hexdigest()=='369cf98f32e91d01cd6704240796ee721b7977e7b944cdace3ed358686acd69d'
assert (L/(S+'-attempt1-'+mods[1]+'.v')).read_text()==original and (L/(S+'-attempt2-'+mods[1]+'.v')).read_text()==corrected
assert corrected.count('intros Set Bound Actual.')==1 and corrected.count('armed old Set)')==1
final=corrected.replace('intros Set Bound Actual.','intros Write Bound Actual.').replace('armed old Set)','armed old Write)')
assert sp['sources'][mods[1]]['source_text']==final
strip=lambda s:re.sub(r'Proof\..*?Qed\.','Proof. Qed.',s,flags=re.S)
assert strip(final)==strip(corrected)
finaldiff=''.join(''.join(difflib.unified_diff(first['sources'][name]['source_text'].splitlines(True),sp['sources'][name]['source_text'].splitlines(True),fromfile='frozen-v1/'+name+'.v',tofile='local-pass/'+name+'.v')) for name in mods)
assert Path(p['final_source_diff']).read_text()==finaldiff and sha(p['final_source_diff'])==p['final_source_diff_sha256']
seen=set()
def visit(name):
 if name in seen:return
 seen.add(name);q=R/'rocq'/(name+'.v');assert sha(q)==allpairs[name]['source_sha256']
 for block in re.findall(r'From ConLeche Require Import\s+([\w\s]+)\.',q.read_text()):
  for dep in block.split():visit(dep)
for name in mods:
 row=sp['sources'][name];assert Path(row['path']).read_text()==row['source_text'] and row['sha256']==p['new_objects'][name]['source_sha256']
 assert not re.search(r'\b(?:Axiom|Axioms|Admitted|admit|Admit|Parameter)\b',re.sub(r'\(\*.*?\*\)','',row['source_text'],flags=re.S));visit(name)
 for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(Path(p['successful_source_object_snapshot'])/(name+ext))==p['new_objects'][name][key]
 for provider,pair in sp['accepted_direct_provider_tables'][name].items():
  assert c['objects'][provider]=={k:pair[k] for k in ['source_sha256','object_sha256']}
  assert sha(pair['source_path'])==pair['source_sha256'] and sha(pair['object_path'])==pair['object_sha256']
assert len(seen)==1725 and len(seen&set(c['objects']))==1723
for q in [R/p['kernel_log'],Path(p['audit_receipt']),Path(p['stdoutstderr']),Path(p['audited_objects_output']),R/p['expected_checkpoint']]:assert not q.exists(),q
s=H.read_text();assert s.index('if args.review_only:')<s.index("for name in ['emit_rocq_usage.py'")<s.index('p=subprocess.Popen')
review=subprocess.run(p['review_invocation'],capture_output=True,text=True,check=True)
expected='MAIN4428_METADATA_ONLY_PASS:4426 exact prior pairs+2 preserved local-pass pairs;703 libraries;3705 runtime; no compiler or checker launched\n'
assert review.stdout==expected and review.stderr==''
result={'status':'main4428_two_target_kernel_metadata_review_passed_no_checker','proposal_sha256':sha(P),'helper_sha256':sha(H),'reviewer_sha256':sha(__file__),'prior_checkpoint_sha256':sha(C),'source_plan_sha256':sha(SP),'root_final_source_review_sha256':sha(sp['root_final_source_review']),'prior_pairs':4426,'new_pairs':p['new_objects'],'all_pairs':4428,'firstcheck_receipts':expected_receipts,'passed_Order_reused_without_rebuild':True,'all_three_attempts_and_source_versions_preserved':True,'four_Section_parameter_applications_checked_distinct_from_proof_local_reserved_binder_repair':True,'no_added_premises_or_imports':True,'evidence_files':42,'transitive_source_modules':1725,'old_provider_modules':1723,'copied_libraries':703,'native_runtime_artifacts':3705,'entire_helper_exact_label_module_baseline_derivative':True,'monitor_try_finally_ast_exact':True,'monitor_ast_sha256':hashlib.sha256(dump(monitor(H.read_text())).encode()).hexdigest(),'review_only_exit_code':review.returncode,'review_only_stdout':review.stdout,'all_audit_outputs_absent':True,'guards':p['guards'],'actual_free_kib_admission_floor':None,'native_environment_identical_to_accepted_previous_audit':True,'inherited_relevant_environment_unchanged':True,'no_compiler_checker_Docker_Git_or_parent_action':True,'no_global_registration_or_status_changes':True,'full_port_complete':False,'final_recursive_audit_required':True,'fully_recursive_audited_module_count':3299,'scope':p['scope']}
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
