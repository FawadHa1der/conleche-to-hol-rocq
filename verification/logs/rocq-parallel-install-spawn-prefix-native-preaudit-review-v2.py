"""Read-only audit admission review: no compiler, checker, Git, Docker or parent action."""
from pathlib import Path
import argparse,ast,hashlib,json,os,re,subprocess,sys
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native'
stem='rocq-parallel-install-spawn-prefix'
def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def load(path):return json.loads(Path(path).read_text())
def dump(x):return ast.dump(x,include_attributes=False)
def monitor(s):return next(node for node in ast.walk(ast.parse(s))if isinstance(node,ast.Try)and node.finalbody and any(isinstance(x,ast.While)for x in node.body))
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);a=ap.parse_args();out=Path(a.output);assert not out.exists(),out
P=L/(stem+'-native-audit-proposal-v2.json');assert sha(P)=='6a2c77ea1e8bae5dcddd7833faa758d7b54bd35ec88854141f1737bed008eac7';p=load(P)
assert p['module_count']==4420 and p['prior_module_count']==4418 and p['new_module_count']==2
mods=['SourceParallelInstallTaskOrigins','SourceParallelInstallSpawnPrefix'];assert p['new_modules']==p['new_dependency_order']==mods
C=R/p['prior_checkpoint'];assert sha(C)==p['prior_checkpoint_sha256']=='b718a160f357edcee84e03e0bc3f3c0427d4984d1950b8839693347fb828b8cd';c=load(C)
assert c['module_count']==len(c['objects'])==4418 and c['assumption_categories']=='all four empty'
assert c['final_recursive_audit_required'] and c['fully_recursive_audited_module_count']==3299
H=Path(p['helper']);assert sha(H)==p['helper_sha256']=='aa708c5103e14a645f157a56c22d61984130ab070f218cf70f7171e5c0fe9397'
old=Path(p['predecessor_monitor_source']);assert sha(old)==p['predecessor_helpers'][str(old)]=='5f2deb79df85e952e5998b3bc5b5a745deaa287b4d8a49a5675d375ca61c7b89'
assert dump(monitor(H.read_text()))==dump(monitor(old.read_text()))
assert "['git'" not in H.read_text() and 'docker'not in H.read_text().lower().split('print')[-1].split('export')[0] # no Docker invocation
assert not any(isinstance(node,ast.Call)and isinstance(node.func,ast.Attribute)and node.func.attr in ['check_output','run','Popen']and node.args and isinstance(node.args[0],ast.List)and node.args[0].elts and isinstance(node.args[0].elts[0],ast.Constant)and node.args[0].elts[0].value in ['git','docker'] for node in ast.walk(ast.parse(H.read_text())))
oldp=Path(p['predecessor_audit_proposal']);assert sha(oldp)==p['predecessor_audit_proposal_sha256'];op=load(oldp)
assert p['guards']==op['guards']=={'seconds':600,'rss_kib':12582912,'host_memory_free_percentage_floor':20,'sampling_seconds':0.5}
assert p['native_environment']==op['native_environment'] and p['native_environment']['OCAMLRUNPARAM']=='o=20'
assert p['actual_free_kib_admission_floor']is None
expected=op['command'][:10]+[x for m in mods for x in ['-norec','ConLeche.'+m]];assert p['command']==expected
assert p['kernel_invocation']==[p['python_executable']['path'],str(H),'--audit'] and p['review_invocation']==[p['python_executable']['path'],str(H),'--review-only']
assert sha(sys.executable)==p['python_executable']['sha256']
for key,value in p['inherited_relevant_variables_expected'].items():assert os.environ.get(key)==value,key
for path,h in p['derivation']['preserved_unlaunched_v1'].items():assert sha(path)==h
assert sha(p['derivation']['script'])==p['derivation']['script_sha256']
v1=load(L/(stem+'-native-audit-proposal-v1.json'));assert v1['command'][:10]+v1['command'][12:]==p['command'] and v1['command'][10:12]==['-norec','ConLeche.SourceParallelPostCommitIO']
for key in ['new_objects','source_files','native_environment','guards','kernel_log','audit_receipt','audited_objects_output','successful_source_object_snapshot','setup_metadata','evidence_files']:
 assert p[key]==v1[key],key
assert H.read_text()==Path(v1['helper']).read_text().replace(str(L/(stem+'-native-audit-proposal-v1.json')),str(P))
for path,h in p['setup_metadata'].items():assert sha(path)==h,path
for path,h in p['preserved_failure_archives'].items():assert sha(path)==h,path
# Reject a conflicting duplicate rather than allowing dict merging to hide a changed prior pin.
merged={}
for table in [c['transcription_files'],c['files'],p['source_files'],p['evidence_files']]:
 for path,h in table.items():
  assert path not in merged or merged[path]==h,path
  merged[path]=h
for path,h in merged.items():assert sha(R/path)==h,path
assert set(p['new_objects'])==set(mods) and all(m not in c['objects']for m in mods)
allpairs={**c['objects'],**p['new_objects']};assert len(allpairs)==4420
assert p['source_files']=={'rocq/'+name+'.v':row['source_sha256']for name,row in allpairs.items()}
f=load(R/p['firstcheck_checkpoint']);assert sha(R/p['firstcheck_checkpoint'])==p['firstcheck_checkpoint_sha256']=='c1d35cd33691cc98f4c82293411aefd4d56799382b462f649ce3f6d1158f77d1'
assert f['helper_exit_code']==0 and f['helper_exited_and_reaped'] and f['passed_modules']==mods
log=Path(p['firstcheck_log']);assert sha(log)==p['firstcheck_log_sha256']=='1ae9dafb6ff2f84cc8c05eb095b4f4372c4c89762ed9922277a9b6347a5a35c8'
for name,row in p['new_objects'].items():
 assert f['outputs'][name]=={'.v':row['source_sha256'],'.vo':row['object_sha256']}
 assert sha(L/(stem+'-attempt3-'+name+'.v'))==row['source_sha256']
 for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(Path(p['successful_source_object_snapshot'])/(name+ext))==row[key]
S=R/p['source_plan'];assert sha(S)==p['source_plan_sha256'];sp=load(S)
SR=R/p['independent_source_review'];assert sha(SR)==p['independent_source_review_sha256'];sr=load(SR)
assert p['explicit_remaining_boundaries']==sp['explicit_remaining_boundaries']
seen=set()
def visit(name):
 if name in seen:return
 seen.add(name);path=R/'rocq'/(name+'.v');s=path.read_text();assert sha(path)==sr['transitive_source_closure']['source_sha256'][name]==allpairs[name]['source_sha256']
 for block in re.findall(r'From ConLeche Require Import\s+([\w\s]+)\.',s):
  for dep in block.split():visit(dep)
for name in mods:
 row=sp['sources'][name];assert Path(row['path']).read_text()==row['source_text'] and row['sha256']==p['new_objects'][name]['source_sha256']
 assert not re.search(r'\b(?:Admitted|Axiom|Axioms|admit|Admit)\b',re.sub(r'\(\*.*?\*\)','',row['source_text'],flags=re.S));visit(name)
assert len(seen)==1659 and len(seen&set(c['objects']))==1657
assert set(sr['transitive_source_closure']['source_sha256'])==seen
# Private registration proposal adds exactly two compiled modules in dependency order.
for path,h in p['original_registration_files'].items():assert sha(R/path)==h==c['files'][path]
reg=Path(p['proposed_registration_directory']);s=(R/'rocq/verify.sh').read_text();needle='coqc -R . ConLeche SourceParallelPostCommitProgramFoundation.v\n';assert s.count(needle)==1
s=s.replace(needle,needle+''.join('coqc -R . ConLeche '+name+'.v\n'for name in mods));needle='  ConLeche.SourceParallelPostCommitProgramFoundation\n';assert s.count(needle)==1
s=s.replace(needle,needle.rstrip('\n')+' \\\n'+''.join('  ConLeche.'+name+(' \\\n'if i<len(mods)-1 else'\n')for i,name in enumerate(mods)))
assert(reg/'verify.sh').read_text()==s
assert(reg/'_CoqProject').read_text()==(R/'rocq/_CoqProject').read_text().rstrip()+'\n'+''.join(name+'.v\n'for name in mods)+'\n'
for path,h in p['proposed_registration_files'].items():assert sha(reg/Path(path).name)==h
for path in [R/p['kernel_log'],Path(p['audit_receipt']),Path(p['audited_objects_output']),Path(p['stdoutstderr']),R/p['expected_checkpoint']]:assert not path.exists(),path
# The pinned helper's review-only branch rehashes all source/object pairs,703 libraries,
# all3705 native runtime artifacts and original evidence, then exits before any subprocess except this Python process.
review=subprocess.run(p['review_invocation'],capture_output=True,text=True,check=True)
expected_stdout='MAIN4420_METADATA_ONLY_PASS:4418 exact prior pairs+2 preserved new pairs;4422 proposed inputs;703 libraries;3705 runtime; no compiler or checker launched\n'
assert review.stdout==expected_stdout and review.stderr==''
assert p['final_recursive_audit_required'] and p['fully_recursive_audited_module_count']==3299 and not p['full_port_complete']
result={'status':'two_target_native_kernel_audit_metadata_read_only_passed_no_checker','proposal_sha256':sha(P),'helper_sha256':sha(H),'reviewer_sha256':sha(__file__),'prior_checkpoint_sha256':sha(C),'source_plan_sha256':sha(S),'independent_source_review_sha256':sha(SR),'firstcheck_checkpoint_sha256':sha(R/p['firstcheck_checkpoint']),'firstcheck_log_sha256':sha(log),'prior_pairs':4418,'new_pairs':p['new_objects'],'source_object_pairs':4420,'proposed_source_registration_inputs':4422,'copied_library_objects':703,'native_runtime_artifacts':3705,'setup_metadata_pins':len(p['setup_metadata']),'preserved_evidence_pins':len(p['evidence_files']),'transitive_source_closure':1659,'old_provider_source_modules':1657,'monitor_try_finally_ast_exact':True,'monitor_ast_sha256':hashlib.sha256(dump(monitor(H.read_text())).encode()).hexdigest(),'review_only_exit_code':review.returncode,'review_only_stdout':review.stdout,'all_attempt1_outputs_absent':True,'guards':p['guards'],'actual_free_kib_admission_floor':None,'native_environment':p['native_environment'],'inherited_relevant_variables_unchanged':True,'no_Docker_or_Git_or_parent_action':True,'native_only_no_compiler_or_kernel_launched':True,'global_registration_unchanged':True,'full_port_complete':False,'fully_recursive_audited_module_count':3299,'final_recursive_audit_required':True,'scope':p['scope'],'source_fidelity_refinements':p['source_fidelity_refinements']}
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
