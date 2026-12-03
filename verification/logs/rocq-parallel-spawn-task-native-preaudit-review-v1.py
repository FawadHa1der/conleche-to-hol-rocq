"""Read-only4426 admission: exact outputs plus separately reconstructed wrapper-failure evidence."""
from pathlib import Path
import argparse,ast,hashlib,json,re,subprocess,sys,os,difflib
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';S='rocq-parallel-spawn-task'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();load=lambda p:json.loads(Path(p).read_text())
def monitor(text):return next(x for x in ast.walk(ast.parse(text)) if isinstance(x,ast.Try) and x.finalbody and any(isinstance(z,ast.While) for z in x.body))
dump=lambda x:ast.dump(x,include_attributes=False)
a=argparse.ArgumentParser();a.add_argument('--output',required=True);a=a.parse_args();out=Path(a.output);assert not out.exists()
P=L/(S+'-native-audit-proposal-v1.json');assert sha(P)=='1a82a6e632ff5f54d011d23cab491ae826b868ef89065c3a69d9fecae4c8337b';p=load(P)
H=Path(p['helper']);assert sha(H)==p['helper_sha256']=='a48dd310303f3b941af0e68cb03b53d54011373cc1bfa14cdbe0f46fcea663d7'
OH=Path(p['predecessor_helper']);assert sha(OH)==p['predecessor_helper_sha256']=='2980aa433550c63e382d1a0846a34c8f9c1ca211ed4dfc901b5d091eba6cc970'
OP=Path(p['predecessor_proposal']);assert sha(OP)==p['predecessor_proposal_sha256']=='e83d69fb7d9be1c87306ee3a179eac8d778e081e408b36556b56249408c18f81';op=load(OP)
mods=['SourceParallelSpawnTaskState','SourceParallelSpawnTaskReference'];assert p['new_modules']==list(p['new_objects'])==mods
expected=OH.read_text().replace(str(OP),str(P)).replace('4424','4426').replace('4422','4424').replace(repr(op['new_modules']),repr(mods))
old="  assert f['helper_exited_and_reaped']and f['helper_exit_code']==row['overall_helper_exit_code']and name in f['passed_modules']"
new="  assert f['strict_builder_exited_and_reaped']and f['strict_builder_exit_code']==row['strict_builder_exit_code']==0 and name in f['passed_modules']\n  assert f['wrapper_exited_and_reaped']and f['wrapper_exit_code']==row['wrapper_exit_code']==1 and f['original_wrapper_receipt_absent']\n  assert not Path(proposal['original_missing_firstcheck_receipt']).exists()"
assert expected.count(old)==1;expected=expected.replace(old,new);assert H.read_text()==expected
assert dump(monitor(expected))==dump(monitor(OH.read_text()))
C=R/p['prior_checkpoint'];assert sha(C)==p['prior_checkpoint_sha256']=='809b6b6f7e6d398274303fb229d64e7286142ab737e56587764acfc457969602';c=load(C)
assert len(c['objects'])==c['module_count']==p['prior_module_count']==4424 and p['module_count']==4426
assert c['assumption_categories']=='all four empty' and c['final_recursive_audit_required'] and p['final_recursive_audit_required']
assert c['fully_recursive_audited_module_count']==p['fully_recursive_audited_module_count']==3299
assert p['guards']==op['guards']=={'seconds':600,'rss_kib':12582912,'host_memory_free_percentage_floor':20,'sampling_seconds':0.5}
assert p['native_environment']==op['native_environment'] and p['native_environment']['OCAMLRUNPARAM']=='o=20' and p['actual_free_kib_admission_floor'] is None
assert p['command']==op['command'][:10]+[x for m in mods for x in ['-norec','ConLeche.'+m]]
assert p['kernel_invocation']==[p['python_executable']['path'],str(H),'--audit'] and p['review_invocation']==[p['python_executable']['path'],str(H),'--review-only']
assert sha(sys.executable)==p['python_executable']['sha256']
for key,value in p['inherited_relevant_variables_expected'].items():assert os.environ.get(key)==value,key
assert not p['registration_mutation'] and not p['compiler_or_kernel_launched'] and not p['full_port_complete']
assert len(p['evidence_files'])==31 and all('-order-' not in path for path in p['evidence_files'])
for path,h in p['evidence_files'].items():assert sha(R/path)==h,path
assert sha(p['root_final_source_review'])==p['root_final_source_review_sha256']=='afc603a4c29768a5ce444f06c6116ddbd008b7bf62aceabba93c5a66d5b34c76'
T=Path(p['terminal_reconstruction']);assert sha(T)==p['terminal_reconstruction_sha256']=='2dfab3bbdb5d1ce0097bb70f334fc17835fbba1f757955708164aa56fe4fe73b';f=load(T)
TR=Path(p['terminal_reconstruction_reviewer']);assert sha(TR)==p['terminal_reconstruction_reviewer_sha256']=='d8af7ebca7b1b9c02f69557c5eda2fbdad36b37b5be0454073be6120cec62199'
terminal_out=out.with_name(out.stem+'-terminal-recheck.json');assert not terminal_out.exists()
terminal_run=subprocess.run([sys.executable,str(TR),'--output',str(terminal_out)],capture_output=True,text=True,check=True)
assert not terminal_run.stderr and sha(terminal_out)==sha(T)
assert f['strict_builder_exit_code']==0 and f['strict_builder_exited_and_reaped'] and f['strict_builder_final_input_recheck_completed']
assert f['wrapper_exit_code']==1 and f['wrapper_exited_and_reaped'] and f['original_wrapper_receipt_absent'] and not Path(p['original_missing_firstcheck_receipt']).exists()
assert f['initial_raw_memory_sample_not_recoverable_from_missing_receipt'] and not f['resource_or_monitor_stop']
for m,row in p['firstcheck_records'].items():
 assert row['receipt']==str(T) and row['receipt_sha256']==sha(T) and row['strict_builder_exit_code']==0 and row['wrapper_exit_code']==1
 assert f['outputs'][m]=={'.v':p['new_objects'][m]['source_sha256'],'.vo':p['new_objects'][m]['object_sha256']}
 assert (row['module_seconds'],row['module_peak_rss_kib'],row['module_minimum_memory_free_percentage'])==(f['compiler_metrics'][m]['seconds'],f['compiler_metrics'][m]['peak_rss_kib'],f['compiler_metrics'][m]['minimum_memory_free_percentage'])
 assert row['module_seconds']<=300 and row['module_peak_rss_kib']<=12582912 and row['module_minimum_memory_free_percentage']>=20
first=load(L/(S+'-firstcheck-source-binding-v1.json'));SP=R/p['source_plan'];assert sha(SP)==p['source_plan_sha256'];sp=load(SP)
state=first['sources'][mods[0]]['source_text'].replace('eapply updated_known;[exact Good| |reflexivity|].','eapply (updated_known(state workers ledger drain(X.Spawning time lane tasks)));[exact Good| |reflexivity|].').replace('eapply updated_known;[exact Good|intros birth Present;exact Present|exact Handle|exact Member].','eapply (updated_known s);[exact Good|intros birth Present;exact Present|exact Handle|exact Member].')
assert sp['sources'][mods[0]]['source_text']==state and sp['sources'][mods[1]]['source_text']==first['sources'][mods[1]]['source_text']
assert p['explicit_remaining_boundaries']==sp['explicit_remaining_boundaries'] and 'No independent kernel acceptance yet.' in p['historical_status_note']
diff=''.join(''.join(difflib.unified_diff(first['sources'][m]['source_text'].splitlines(True),sp['sources'][m]['source_text'].splitlines(True),fromfile='frozen-v1/'+m+'.v',tofile='locally-passed/'+m+'.v')) for m in mods)
assert Path(p['final_source_diff']).read_text()==diff and sha(p['final_source_diff'])==p['final_source_diff_sha256']
allpairs={**c['objects'],**p['new_objects']};assert len(allpairs)==4426 and not set(mods)&set(c['objects'])
seen=set()
def visit(name):
 if name in seen:return
 seen.add(name);q=R/'rocq'/(name+'.v');assert sha(q)==allpairs[name]['source_sha256']
 for block in re.findall(r'From ConLeche Require Import\s+([\w\s]+)\.',q.read_text()):
  for dep in block.split():visit(dep)
for name in mods:
 row=sp['sources'][name];assert Path(row['path']).read_text()==row['source_text'] and row['sha256']==p['new_objects'][name]['source_sha256'];visit(name)
 assert not re.search(r'\b(?:Axiom|Axioms|Admitted|admit|Admit|Parameter)\b',re.sub(r'\(\*.*?\*\)','',row['source_text'],flags=re.S))
 for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(Path(p['successful_source_object_snapshot'])/(name+ext))==p['new_objects'][name][key]
assert len(seen)==1723 and len(seen&set(c['objects']))==1721
for q in [R/p['kernel_log'],Path(p['audit_receipt']),Path(p['stdoutstderr']),Path(p['audited_objects_output']),R/p['expected_checkpoint']]:assert not q.exists(),q
assert expected.index('if args.review_only:')<expected.index("for name in ['emit_rocq_usage.py'")<expected.index('p=subprocess.Popen')
review=subprocess.run(p['review_invocation'],capture_output=True,text=True,check=True)
assert review.stdout=='MAIN4426_METADATA_ONLY_PASS:4424 exact prior pairs+2 preserved local-pass pairs;703 libraries;3705 runtime; no compiler or checker launched\n' and not review.stderr
report={'status':'main4426_two_target_kernel_metadata_passed_no_checker','proposal_sha256':sha(P),'helper_sha256':sha(H),'reviewer_sha256':sha(__file__),'prior_checkpoint_sha256':sha(C),'prior_pairs':4424,'new_pairs':p['new_objects'],'all_pairs':4426,'terminal_reconstruction_sha256':sha(T),'terminal_reconstruction_independently_replayed_byte_exact':True,'strict_builder0_wrapper1_missing_receipt_distinguished':True,'root_final_source_review_sha256':p['root_final_source_review_sha256'],'exact_three_State_proof_arguments_only_Reference_unchanged':True,'attempt1_source_failure_and_attempt2_wrapper_failure_preserved':True,'evidence_files':31,'transitive_sources':1723,'old_providers':1721,'copied_libraries':703,'native_runtime_artifacts':3705,'whole_helper_exact_counts_modules_and_terminal_schema_derivative':True,'monitor_try_finally_AST_unchanged':True,'monitor_AST_sha256':hashlib.sha256(dump(monitor(expected)).encode()).hexdigest(),'review_only_exit_code':review.returncode,'all_audit_outputs_absent':True,'guards':p['guards'],'actual_free_kib_admission_floor':None,'inherited_environment_unchanged':True,'no_compiler_checker_Docker_parent_Git_or_shared_metadata_action':True,'full_port_complete':False,'final_recursive_audit_required':True,'fully_recursive_audited_module_count':3299,'scope':p['scope']}
out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
