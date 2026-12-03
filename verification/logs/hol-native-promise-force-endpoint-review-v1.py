"""Independent read-only force11 artifacts, exact audited conclusions, closure and16-parent endpoint review.
No compiler, HOL initializer, FIFO content access, signal, restoration or acceptance promotion.
"""
from pathlib import Path
import argparse,difflib,hashlib,importlib.util,json,re,stat,subprocess,sys,tempfile
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 p=Path(p).resolve(strict=True);assert stat.S_ISREG(p.lstat().st_mode);return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p):return json.loads(Path(p).read_text())
def ref(e):assert sha(e['path'])==e['sha256'];return Path(e['path'])
def run(cmd,timeout=180):
 x=subprocess.run(cmd,capture_output=True,text=True,timeout=timeout);assert x.returncode==0,(x.stdout,x.stderr);return json.loads(x.stdout)
a=argparse.ArgumentParser();a.add_argument('--output',required=True);args=a.parse_args();out=Path(args.output);assert not out.exists()
M=L/'hol-native-promise-force-endpoint-plan-v1.json';assert sha(M)=='c4c0f5ae227fd7bf0b344a1d934a5a4e79672e57066160c03d470fa3dabd3229';m=load(M)
C=ref(m['proof_checkpoint']);c=load(C);P=ref(m['proof_proposal']);q=load(P);p=load(ref(q['base_proposal']));p.update(q['overrides']);p['limits']=q['limits']
assert c['proposal_sha256']==sha(P)and c['status']=='native_promise_force_proof_ready_pending_independent_review'
assert c['new_parent_retained']and c['child_actual_exit_verified']and c['old_parent_never_signalled']and c['native15_preserved']
assert c['linux48_terminal_historical']and not c['linux_liveness_or_restoration_claim']
assert c['guard_stop']is None and c['exception']is None and c['cleanup']==[]and c['closed_exports']==11 and c['source_axioms']==3
assert c['limits']==p['limits']==dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=4194304)
assert c['new_parent_identity']==m['expected_new_parent']and c['new_baseline_units']==p['expected_baseline_units']and len(c['new_baseline_units'])==437
recipepath=ref(m['recipe']);recipe=load(recipepath);result=load(ref(m['recipe_result']))
assert result['recipe_sha256']==sha(recipepath)and result['status']=='one_force_proof_returned_success_pending_independent_endpoint_review'
assert result['independent_acceptance_not_performed']and not result['automatic_retry_performed']and not result['acceptance_promotion_performed']and result['source_compile_count']==1
assert [x['name']for x in result['stages']]==['source','controls','proof']and result['new_parent_identity']==c['new_parent_identity']
V=ref(recipe['validator']);assert sha(V)=='4fef3379ce97ef48402606ec6e8a3bca799b11a920fb735b552f7aa6491bd921'
spec=importlib.util.spec_from_file_location('force_endpoint_artifacts',V);v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v)
i,ct,pt=v.inputs(recipe);sq=load(ref(i['source_proposal']));stages=recipe['stages']
for stage,record in zip(stages,result['stages']):
 assert str(ref(record['receipt']))==stage['receipt']and str(ref(record['wrapper']))==stage['wrapper']
 w=load(stage['wrapper']);assert w['helper_exit_code']==0 and w['helper_reaped']and w['remaining_helper_group']==[]and w['helper_group_readback_error']is None and w['exception']is None and not w['stop_forwarded_to_exact_helper']
 assert w['status']=='single_recipe_helper_terminal'and w['stage']==stage['name']and not w['automatic_retry_performed']and not w['acceptance_promotion_performed']
 assert sha(w['raw_checkpoint'])==w['raw_checkpoint_sha256']==w['durable_checkpoint_sha256']==sha(stage['receipt'])
 assert w['stdoutstderr']==stage['stdoutstderr']and sha(w['stdoutstderr'])==w['stdoutstderr_sha256']
 for archive in w.get('archived_raw_files',[]):assert sha(archive['original'])==sha(archive['path'])==archive['sha256']
sa=v.source_actual(recipe,live=False);saold=load(recipe['source_artifact_review']);ca=v.controls_actual(recipe,stages[1]['receipt'],stages[1]['wrapper'])
assert {k:x for k,x in sa.items()if k not in ['current15','live_readback_skipped']}=={k:x for k,x in saold.items()if k not in ['current15','live_readback_skipped']}
assert not saold['live_readback_skipped']and saold['current15']==load(ref(m['historical_four_failure_report']))
assert ca==load(recipe['controls_artifact_review'])and sa['crc_comparisons']==600 and ca['crc_comparisons']==772 and ca['exact11_conclusion_auditor']
# Reconstruct precisely the orchestrator's allowed measured-artifact additions.
def additions(*paths):
 d={}
 for path in paths:
  path=Path(path);d[str(path)]=sha(path)
  if path.name.endswith('checkpoint.json'):
   for name,h in load(path).get('artifacts',{}).items():assert sha(name)==h;d[name]=h
 return d
extra=dict(recipe['files']);extra[str(recipepath)]=sha(recipepath)
extra.update(additions(stages[0]['receipt'],stages[0]['wrapper'],stages[0]['stdoutstderr'],recipe['source_artifact_review']))
actualc=load(recipe['future_controls_proposal']);assert v.controls_derivative(ct,actualc,Path(stages[0]['receipt']),extra)
extra.update(additions(stages[1]['receipt'],stages[1]['wrapper'],stages[1]['stdoutstderr'],recipe['controls_artifact_review'],recipe['future_controls_proposal'],recipe['source_materialization_report']))
assert v.additions_allowed(pt,q,extra)
pins=v.pins(q,load(ref(q['base_proposal'])))
source=ref(sq['source']).read_text();terms=re.findall(r'(?m)^let (SOURCE_\w+) = prove\s*\(\s*`([^`]*)`',source)
assert len(terms)==11 and not re.search(r'\b(new_axiom|mk_thm|CHEAT_TAC|Obj\.magic)\b',source)
expected=[('Source_actual_promise_force.'+name,text)for name,text in terms];assert [name for name,text in expected]==p['expected_exports']
assert [{'name':name,'text':text,'sha256':hashlib.sha256(text.encode()).hexdigest()}for name,text in expected]==i['literal_conclusions']
auditor=ref(ct['controls'][1]['source']);audit=auditor.read_text();block='let native_promise_force_expected = [\n'+''.join('  ('+json.dumps(name)+', '+json.dumps(text)+');\n'for name,text in expected)+']\n'
assert audit.count(block)==1 and 'aconv (concl th) (parse_term expected_text)'in audit and 'hyp th <> [] || frees (concl th) <> []'in audit
for control in ct['controls']:
 code=ref(control['source']).read_text()
 assert 'List.length actual <> 3'in code and 'Native_core_audit.native_core_expected_axioms'in code
 assert 'not (List.for_all (fun th -> hyp th = []) (definitions ()))'in code and 'not (List.for_all (fun th -> hyp th = []) (basic_rewrites ()))'in code
 assert 'Native_session_entry.'not in code
T=Path(tempfile.mkdtemp(prefix='conleche-force-endpoint-readonly-'))
idlepath=L/'hol-native-promise-force-idle-v1.py';assert sha(idlepath)=='fa996c2f44490c1acc95c20bcda96b0207bcba15fc0ad9345112762de1217cc0';idle=run([sys.executable,str(idlepath)])
assert idle['force_success']['new_parent']==c['new_parent_identity']and idle['force_success']['baseline_units']==437 and idle['force_success']['closed_exports']==11
freepath=ref(m['raw_free_decoder']);oldfree=ref(m['raw_free_decoder_original']);freecode=oldfree.read_text().replace('assert len(data)==21','assert len(data)==11').replace("'export_count':21","'export_count':11")
assert freepath.read_text()==freecode and ref(m['raw_free_decoder_diff']).read_text()==''.join(difflib.unified_diff(oldfree.read_text().splitlines(True),freecode.splitlines(True),fromfile=str(oldfree),tofile=str(freepath)))
free=run([sys.executable,str(freepath),'--ledger',c['export_ledger'],'--ledger-sha256',c['export_ledger_sha256']],30)
assert free['export_count']==11 and free['nonclosed_exports']==[]and free['pure_decoder_regression_cases']==11 and [x['name']for x in free['exports']]==p['expected_exports']
request=Path(p['request_directory'])/'request.txt';encoded=('\t'.join(p['load_objects'])+'\n').encode();assert request.read_bytes()==encoded and len(encoded)==644 and sha(request)==p['request_sha256']==c['request_sha256']
writer=c['request_write_state'];assert c['request_frame_complete']and writer['offset']==c['request_bytes']==644 and c['acknowledged_identity']==c['child_identity']
position=0
for x in writer['calls']:assert x['offset']==position and 0<x['count']<=x['requested']<=c['pipe_buf'];position+=x['count']
assert position==644 and not writer['events']
initial=c['initial_host_sample'];assert initial['actual_free_kib']>=4194304 and initial['pressure_free_percent']>=20
samples=c['samples'];assert samples and all(x['seconds']<=c['elapsed_seconds']for x in samples)and all(x['seconds']<=y['seconds']for x,y in zip(samples,samples[1:]))
peak=max(x['new_groups_rss_kib']for x in samples);minimum_free=min([initial['actual_free_kib']]+[x['host']['actual_free_kib']for x in samples]);minimum_percent=min([initial['pressure_free_percent']]+[x['host']['pressure_free_percent']for x in samples])
assert peak==c['peak_new_groups_rss_kib']<=1048576 and minimum_free==c['minimum_actual_free_kib']>=2097152 and minimum_percent==c['minimum_pressure_free_percent']>=20 and c['elapsed_seconds']<180
for sample in samples:assert sum(x['rss_kib']for x in sample['processes'])==sample['new_groups_rss_kib']and not any(x['pid']==36025 for x in sample['processes'])
parentspath=L/'hol-native-promise-force-retained-parents-review-v1.py';assert sha(parentspath)=='7c284734c414e7c95d8babf87f1d20e8cc7219591baa9fbf4e50289d7d241c86'
parentsout=T/'parents16.json';run([sys.executable,str(parentspath),'--output',str(parentsout)]);parents=load(parentsout)
assert parents['native_count']==16 and parents['linux_terminal_count']==48 and parents['linux_live_count_claimed']==0
assert parents['force_executed_failure_count']==4 and parents['force_deadline_failure_count']==1 and parents['force_ordinary_failure_count']==3
assert parents['force_success']==idle['force_success']and parents['no_unreviewed_trailing_log']and parents['new_promise_birth_prefix_and_success_checked']==idle
assert sha(parentsout)=='0ad5cd9cf3ddb186ce5942c05f38e2a9391ba2df2b249e3bec8c11b8d0ceea8e'
stop=load(ref(m['source_prelaunch5_preserved']));assert stop['executed_compilers_in_stopped_recipe']==0 and stop['executed_proof_requests_in_stopped_recipe']==0
assert load(ref(stop['result']))['source_compile_count']==0 and load(ref(stop['wrapper']))['raw_checkpoint_absent']
# That historical source admission never created its old build directory; the unused control/proof paths were subsequently consumed by this exact successful recipe.
assert not Path(load(ref(stop['source_proposal']))['build_directory']).exists()
ref(m['source3gib_policy']);ref(m['source3gib_policy_review']);lower=load(ref(m['lower512_candidate_unlaunched']));assert all(not Path(x['path']).exists()for x in lower['runtime_paths'])
rows=subprocess.check_output(['/bin/ps','-axo','pid=,pgid='],text=True,timeout=10).splitlines()
for stage in stages:
 w=load(stage['wrapper']);assert not any(w['helper_pid']in [int(x)for x in row.split()]for row in rows)
warnings=[line for line in Path(c['target_log']).read_text().splitlines()if 'Warning'in line]
r=dict(status='native_promise_force11_endpoint_read_only_review_passed_pending_root_acceptance',plan_sha256=sha(M),checkpoint_sha256=sha(C),proposal_sha256=sha(P),reviewer_sha256=sha(__file__),actual_proof_pins=len(pins),source_artifact_review=sa,controls_artifact_review=ca,historical_source_live_readback_preserved=True,raw_free_variable_review=free,exact11_expected_conclusion_audit=True,exact3_source_axiom_audit=True,definition_and_rewrite_closure_audit=True,complete_write_ledger=writer,idle=idle,current_parent_review=parents,current_parent_review_sha256=sha(parentsout),fresh_source_units=1,loaded_objects=4,baseline_units=437,closed_exports=11,source_axioms=3,new_parent=c['new_parent_identity'],elapsed_seconds=c['elapsed_seconds'],peak_new_groups_rss_kib=peak,minimum_actual_free_kib=minimum_free,minimum_pressure_free_percent=minimum_percent,source_limits=sq['limits'],controls_limits=ct['limits'],proof_limits=q['limits'],future_uninitialized_controller_exclusions=p['new_parent_uninitialized_globals_for_future_admission'],preserved_force_executed_failures=4,source_prelaunch5_separate=True,lower512_candidate_unlaunched=True,retention='16 exact native live identities;48 Linux identities terminal historical after external container exit; no restoration claim.',warnings_retained=warnings,scope=m['source_scope'],no_further_runtime_or_acceptance_action=True)
out.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(dict(status=r['status'],output=str(out),sha256=sha(out)),indent=2))
