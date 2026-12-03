"""Read-only admission for two locally passed targets; no compiler/checker/Git/Docker/parent action."""
from pathlib import Path
import argparse,ast,hashlib,json,re,subprocess,sys,os,difflib
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native';S='rocq-parallel-main-stored-drain'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def monitor(s):return next(x for x in ast.walk(ast.parse(s))if isinstance(x,ast.Try)and x.finalbody and any(isinstance(z,ast.While)for z in x.body))
def dump(x):return ast.dump(x,include_attributes=False)
a=argparse.ArgumentParser();a.add_argument('--output',required=True);a=a.parse_args();out=Path(a.output);assert not out.exists()
P=L/(S+'-native-audit-proposal-v1.json');assert sha(P)=='e83d69fb7d9be1c87306ee3a179eac8d778e081e408b36556b56249408c18f81';p=load(P)
H=Path(p['helper']);assert sha(H)==p['helper_sha256']=='2980aa433550c63e382d1a0846a34c8f9c1ca211ed4dfc901b5d091eba6cc970'
old=Path(p['predecessor_helper']);assert sha(old)==p['predecessor_helper_sha256']=='a969167291935238b1b8d076ef0a93e357fdff2c5b8dd5ed9074f4da2cd1878f'
assert dump(monitor(H.read_text()))==dump(monitor(old.read_text()))
OP=Path(p['predecessor_proposal']);assert sha(OP)==p['predecessor_proposal_sha256']=='d1550ce5a6eca9ea898ff0d86eb841b34eb5adbfaff22bd08c3a8246376103f0';op=load(OP)
mods=['SourceTypedRefReadOnlyValue','SourceParallelMainStoredDrain'];assert p['new_modules']==list(p['new_objects'])==mods
assert H.read_text()==old.read_text().replace(str(OP),str(P)).replace('4422','4424').replace('4420','4422').replace("['SourceParallelWorkerTaskStore','SourceParallelStoredTaskEffects']",repr(mods))
assert p['module_count']==4424 and p['prior_module_count']==4422
C=R/p['prior_checkpoint'];assert sha(C)==p['prior_checkpoint_sha256']=='6bbe9c7344b8feba7deae062e2daa1f27c4d9dcc874c7f8006eb7b1088bdbc0a';c=load(C)
assert c['module_count']==len(c['objects'])==4422 and c['assumption_categories']=='all four empty'
assert c['final_recursive_audit_required']and p['final_recursive_audit_required']and c['fully_recursive_audited_module_count']==p['fully_recursive_audited_module_count']==3299
assert p['guards']==op['guards']==dict(seconds=600,rss_kib=12582912,host_memory_free_percentage_floor=20,sampling_seconds=0.5)
assert p['native_environment']==op['native_environment']and p['native_environment']['OCAMLRUNPARAM']=='o=20'and p['actual_free_kib_admission_floor']is None
assert p['command']==op['command'][:10]+[x for m in mods for x in ['-norec','ConLeche.'+m]]
assert p['kernel_invocation']==[p['python_executable']['path'],str(H),'--audit']and p['review_invocation']==[p['python_executable']['path'],str(H),'--review-only']
assert sha(sys.executable)==p['python_executable']['sha256']
for key,value in p['inherited_relevant_variables_expected'].items():assert os.environ.get(key)==value,key
assert not p['registration_mutation']and not p['compiler_or_kernel_launched']and not p['full_port_complete']
assert len(p['evidence_files'])==35
for path,h in p['evidence_files'].items():assert sha(R/path)==h,path
SP=R/p['source_plan'];assert sha(SP)==p['source_plan_sha256']=='a6f461f6db96726fa60ca7302d16d2a4f1b381aa9564b732631948135057f941';sp=load(SP)
assert p['explicit_remaining_boundaries']==sp['explicit_remaining_boundaries'][1:]
assert 'Both complete modules now locally compile, but neither is independently kernel accepted.'in p['historical_status_note']
assert 'constructed successful-flush erasure witness, not a derived full driver trace'in p['scope']
allpairs={**c['objects'],**p['new_objects']};assert len(allpairs)==4424 and not set(mods)&set(c['objects'])
expected_receipts={mods[0]:'2b09d14f1211b5d68c099de9b9a644c4c5c268aaecbfb1fc43efe337abd73663',mods[1]:'23e06f79317b433a9db09fbd6ae89a8e8a17731fce5484ef2f8a54174c5c6d5c'}
for name,row in p['firstcheck_records'].items():
 assert sha(row['receipt'])==row['receipt_sha256']==expected_receipts[name];f=load(row['receipt']);assert f['helper_exited_and_reaped']and name in f['passed_modules']
 assert row['module_compiler_exit_code']==0 and f['outputs'][name]=={'.v':p['new_objects'][name]['source_sha256'],'.vo':p['new_objects'][name]['object_sha256']}
 assert f['helper_exit_code']==row['overall_helper_exit_code']==(1 if name==mods[0]else 0)
 assert row['module_peak_rss_kib']<=12582912 and row['module_seconds']<=300 and row['module_minimum_memory_free_percentage']>=20
assert load(p['firstcheck_records'][mods[0]]['receipt'])['passed_modules']==[mods[0]]
assert load(p['firstcheck_records'][mods[1]]['receipt'])['passed_modules']==[mods[1]]
for attempt in [1,2,3]:
 f=load(L/(S+f'-firstcheck-attempt{attempt}-checkpoint.json'));assert f['helper_exited_and_reaped']and f['helper_exit_code']==(0 if attempt==3 else 1)
 text=(L/(S+f'-firstcheck-attempt{attempt}.log')).read_text();assert 'RESOURCE STOP'not in text and 'MONITOR ERROR'not in text
first=load(L/(S+'-source-proposal-v1.json'))
readonly=first['sources'][mods[0]]['source_text'].replace('eapply W.invoked;[exact Safe|exact I|exact Invoke].','eapply (W.invoked V R None who H.Get s out);[exact Safe|exact I|exact Invoke].').replace('by(eapply W.invoked;[exact Safe|exact I|exact Invoke]).','by(eapply (W.invoked V R None who H.Get s mid);[exact Safe|exact I|exact Invoke]).')
main=first['sources'][mods[1]]['source_text'].replace('From Stdlib Require Import Lists.List.\n','From Stdlib Require Import Lists.List.\nFrom Stdlib Require Import Arith.PeanoNat.\n')
assert sp['sources'][mods[0]]['source_text']==readonly and sp['sources'][mods[1]]['source_text']==main
finaldiff=''.join(''.join(difflib.unified_diff(first['sources'][name]['source_text'].splitlines(True),sp['sources'][name]['source_text'].splitlines(True),fromfile='frozen-v1/'+name+'.v',tofile='locally-passed/'+name+'.v'))for name in mods)
assert Path(p['final_source_diff']).read_text()==finaldiff and sha(p['final_source_diff'])==p['final_source_diff_sha256']
seen=set()
def visit(name):
 if name in seen:return
 seen.add(name);q=R/'rocq'/(name+'.v');assert sha(q)==allpairs[name]['source_sha256']
 for block in re.findall(r'From ConLeche Require Import\s+([\w\s]+)\.',q.read_text()):
  for dep in block.split():visit(dep)
for name in mods:
 row=sp['sources'][name];assert Path(row['path']).read_text()==row['source_text']and row['sha256']==p['new_objects'][name]['source_sha256']
 assert not re.search(r'\b(?:Axiom|Axioms|Admitted|admit|Admit|Parameter)\b',re.sub(r'\(\*.*?\*\)','',row['source_text'],flags=re.S));visit(name)
 for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(Path(p['successful_source_object_snapshot'])/(name+ext))==p['new_objects'][name][key]
assert len(seen)==1726 and len(seen&set(c['objects']))==1724
for q in [R/p['kernel_log'],Path(p['audit_receipt']),Path(p['stdoutstderr']),Path(p['audited_objects_output']),R/p['expected_checkpoint']]:assert not q.exists(),q
s=H.read_text();tree=ast.parse(s)
for node in ast.walk(tree):
 if isinstance(node,ast.Call)and isinstance(node.func,ast.Attribute)and node.func.attr in ['Popen','run','check_output']and node.args and isinstance(node.args[0],ast.List)and node.args[0].elts:
  first_arg=node.args[0].elts[0];assert not(isinstance(first_arg,ast.Constant)and first_arg.value in ['git','docker'])
assert s.index('if args.review_only:')<s.index("for name in ['emit_rocq_usage.py'")<s.index('p=subprocess.Popen')
review=subprocess.run(p['review_invocation'],capture_output=True,text=True,check=True)
expected='MAIN4424_METADATA_ONLY_PASS:4422 exact prior pairs+2 preserved local-pass pairs;703 libraries;3705 runtime; no compiler or checker launched\n'
assert review.stdout==expected and review.stderr==''
result={'status':'main4424_two_target_kernel_metadata_review_passed_no_checker','proposal_sha256':sha(P),'helper_sha256':sha(H),'reviewer_sha256':sha(__file__),'prior_checkpoint_sha256':sha(C),'source_plan_sha256':sha(SP),'prior_pairs':4422,'new_pairs':p['new_objects'],'all_pairs':4424,'firstcheck_receipts':expected_receipts,'firstcheck_results_from_distinct_attempts_explicit':True,'passed_readonly_reused_without_rebuild':True,'all_three_attempts_and_source_versions_preserved':True,'exact_final_diff_verified_no_statement_definition_change':True,'evidence_files':35,'transitive_source_modules':1726,'old_provider_modules':1724,'copied_libraries':703,'native_runtime_artifacts':3705,'entire_helper_exact_label_module_baseline_derivative':True,'monitor_try_finally_ast_exact':True,'monitor_ast_sha256':hashlib.sha256(dump(monitor(H.read_text())).encode()).hexdigest(),'review_only_exit_code':review.returncode,'review_only_stdout':review.stdout,'all_audit_outputs_absent':True,'guards':p['guards'],'actual_free_kib_admission_floor':None,'native_environment_identical_to_accepted_previous_audit':True,'inherited_relevant_environment_unchanged':True,'no_compiler_checker_Docker_Git_or_parent_action':True,'no_global_registration_or_status_changes':True,'full_port_complete':False,'final_recursive_audit_required':True,'fully_recursive_audited_module_count':3299,'scope':p['scope']}
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
