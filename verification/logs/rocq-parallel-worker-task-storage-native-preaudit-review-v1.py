"""Read-only admission for two local-pass targets; no compiler/checker/Git/Docker/parent action."""
from pathlib import Path
import argparse,ast,hashlib,json,re,subprocess,sys,os
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native';S='rocq-parallel-worker-task-storage'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def monitor(s):return next(x for x in ast.walk(ast.parse(s))if isinstance(x,ast.Try)and x.finalbody and any(isinstance(z,ast.While)for z in x.body))
def dump(x):return ast.dump(x,include_attributes=False)
a=argparse.ArgumentParser();a.add_argument('--output',required=True);a=a.parse_args();out=Path(a.output);assert not out.exists()
P=L/(S+'-native-audit-proposal-v1.json');assert sha(P)=='d1550ce5a6eca9ea898ff0d86eb841b34eb5adbfaff22bd08c3a8246376103f0';p=load(P)
H=Path(p['helper']);assert sha(H)==p['helper_sha256']=='a969167291935238b1b8d076ef0a93e357fdff2c5b8dd5ed9074f4da2cd1878f'
old=Path(p['predecessor_helper']);assert sha(old)==p['predecessor_helper_sha256']=='aa708c5103e14a645f157a56c22d61984130ab070f218cf70f7171e5c0fe9397'
assert dump(monitor(H.read_text()))==dump(monitor(old.read_text()))
OP=Path(p['predecessor_proposal']);assert sha(OP)==p['predecessor_proposal_sha256']=='6a2c77ea1e8bae5dcddd7833faa758d7b54bd35ec88854141f1737bed008eac7';op=load(OP)
mods=['SourceParallelWorkerTaskStore','SourceParallelStoredTaskEffects'];assert p['new_modules']==list(p['new_objects'])==mods
assert p['module_count']==4422 and p['prior_module_count']==4420
C=R/p['prior_checkpoint'];assert sha(C)==p['prior_checkpoint_sha256']=='0f44f34692cc89b8e5a511a2f5aee2fef3fe044c9ae320affb01fc36e6935c0c';c=load(C)
assert c['module_count']==len(c['objects'])==4420 and c['assumption_categories']=='all four empty'
assert c['final_recursive_audit_required']and p['final_recursive_audit_required']and c['fully_recursive_audited_module_count']==p['fully_recursive_audited_module_count']==3299
assert p['guards']==op['guards']==dict(seconds=600,rss_kib=12582912,host_memory_free_percentage_floor=20,sampling_seconds=0.5)
assert p['native_environment']==op['native_environment']and p['native_environment']['OCAMLRUNPARAM']=='o=20'and p['actual_free_kib_admission_floor']is None
assert p['command']==op['command'][:10]+[x for m in mods for x in ['-norec','ConLeche.'+m]]
assert p['kernel_invocation']==[p['python_executable']['path'],str(H),'--audit']and p['review_invocation']==[p['python_executable']['path'],str(H),'--review-only']
assert sha(sys.executable)==p['python_executable']['sha256']
for key,value in p['inherited_relevant_variables_expected'].items():assert os.environ.get(key)==value,key
assert not p['registration_mutation']and not p['compiler_or_kernel_launched']and not p['full_port_complete']
assert len(p['evidence_files'])==80
for path,h in p['evidence_files'].items():assert sha(R/path)==h,path
SP=R/p['source_plan'];assert sha(SP)==p['source_plan_sha256']=='3d8d3be2b4b0c59491fd00a9a17161a9fea5de9b497c7300ec1f8ca243df56d9';sp=load(SP)
assert p['explicit_remaining_boundaries']==sp['remaining_obligations'][1:]
allpairs={**c['objects'],**p['new_objects']};assert len(allpairs)==4422 and not set(mods)&set(c['objects'])
expected_receipts={'SourceParallelWorkerTaskStore':'4e10213eb22ea7d1c6dbdf7d12794a7fff98222c125aa3e1e1cb93a219d9700a','SourceParallelStoredTaskEffects':'d6480830e65abde4dbcaefddb0f2b176f07f2dea190eebecc3c6ee1ba82f8616'}
for name,row in p['firstcheck_records'].items():
 assert sha(row['receipt'])==row['receipt_sha256']==expected_receipts[name];f=load(row['receipt']);assert f['helper_exited_and_reaped']and name in f['passed_modules']
 assert row['module_compiler_exit_code']==0 and f['outputs'][name]=={'.v':p['new_objects'][name]['source_sha256'],'.vo':p['new_objects'][name]['object_sha256']}
 assert f['helper_exit_code']==row['overall_helper_exit_code']==(1 if name==mods[0]else 0)
 assert row['module_peak_rss_kib']<=12582912 and row['module_seconds']<=300 and row['module_minimum_memory_free_percentage']>=20
assert load(p['firstcheck_records'][mods[0]]['receipt'])['passed_modules']==[mods[0]]
assert load(p['firstcheck_records'][mods[1]]['receipt'])['passed_modules']==[mods[1]]
seen=set()
def visit(name):
 if name in seen:return
 seen.add(name);q=R/'rocq'/(name+'.v');assert sha(q)==sp['transitive_source_closure']['source_sha256'][name]==allpairs[name]['source_sha256']
 for block in re.findall(r'From ConLeche Require Import\s+([\w\s]+)\.',q.read_text()):
  for dep in block.split():visit(dep)
for name in mods:
 row=sp['sources'][name];assert Path(row['path']).read_text()==row['source_text']and row['sha256']==p['new_objects'][name]['source_sha256']
 assert not re.search(r'\b(?:Axiom|Axioms|Admitted|admit|Admit)\b',re.sub(r'\(\*.*?\*\)','',row['source_text'],flags=re.S));visit(name)
 for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(Path(p['successful_source_object_snapshot'])/(name+ext))==p['new_objects'][name][key]
assert len(seen)==1618 and len(seen&set(c['objects']))==1616 and seen==set(sp['transitive_source_closure']['source_sha256'])
for q in [R/p['kernel_log'],Path(p['audit_receipt']),Path(p['stdoutstderr']),Path(p['audited_objects_output']),R/p['expected_checkpoint']]:assert not q.exists(),q
# Full original audit monitor is preserved; metadata checks precede the mode branch.
# The review branch exits before emit --check and before any process/kernelexecution.
s=H.read_text();tree=ast.parse(s)
for node in ast.walk(tree):
 if isinstance(node,ast.Call)and isinstance(node.func,ast.Attribute)and node.func.attr in ['Popen','run','check_output']and node.args and isinstance(node.args[0],ast.List)and node.args[0].elts:
  first=node.args[0].elts[0];assert not(isinstance(first,ast.Constant)and first.value in ['git','docker'])
assert s.index('if args.review_only:')<s.index("for name in ['emit_rocq_usage.py'")<s.index('p=subprocess.Popen')
# Authoritative helper rehashes all4422 pairs,703 copied libraries and3705 runtime artifacts;
# --review-only does not enter the compiler/checker branch.
review=subprocess.run(p['review_invocation'],capture_output=True,text=True,check=True)
expected='MAIN4422_METADATA_ONLY_PASS:4420 exact prior pairs+2 preserved local-pass pairs;703 libraries;3705 runtime; no compiler or checker launched\n'
assert review.stdout==expected and review.stderr==''
result={'status':'main4422_two_target_kernel_metadata_review_passed_no_checker','proposal_sha256':sha(P),'helper_sha256':sha(H),'reviewer_sha256':sha(__file__),'prior_checkpoint_sha256':sha(C),'source_plan_sha256':sha(SP),'prior_pairs':4420,'new_pairs':p['new_objects'],'all_pairs':4422,'firstcheck_receipts':expected_receipts,'firstcheck_results_from_distinct_attempts_explicit':True,'passed_store_reused_without_rebuild':True,'all_prior_failures_and_source_versions_preserved':True,'evidence_files':80,'transitive_source_modules':1618,'old_provider_modules':1616,'copied_libraries':703,'native_runtime_artifacts':3705,'monitor_try_finally_ast_exact':True,'monitor_ast_sha256':hashlib.sha256(dump(monitor(H.read_text())).encode()).hexdigest(),'review_only_exit_code':review.returncode,'review_only_stdout':review.stdout,'all_audit_outputs_absent':True,'guards':p['guards'],'actual_free_kib_admission_floor':None,'native_environment_identical_to_accepted_previous_audit':True,'inherited_relevant_environment_unchanged':True,'no_compiler_checker_Docker_Git_or_parent_action':True,'no_global_registration_or_status_changes':True,'full_port_complete':False,'final_recursive_audit_required':True,'fully_recursive_audited_module_count':3299,'scope':p['scope']}
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
