"""Read-only prelaunch-stop and existing compiled-artifact preservation review."""
from pathlib import Path
import argparse,hashlib,importlib.util,json,subprocess,sys,tempfile
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def load(p):return json.loads(Path(p).read_text())
def ref(x):
 p=Path(x['path']);assert sha(p)==x['sha256'];return p
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);args=ap.parse_args();out=Path(args.output);assert not out.exists()
P=L/'hol-native-promise-protocol-proof-prelaunch10-plan-v1.json';assert sha(P)=='9b249fa4e0632a0665d4d03ddeeec8fba2726aa1facdeb818cfe77ae1067f10e';p=load(P)
for x in p.values():
 if isinstance(x,dict)and 'path'in x and 'sha256'in x:ref(x)
recipe=load(ref(p['recipe']));result=load(ref(p['recipe_result']));q=load(ref(p['proof_proposal']));wr=load(ref(p['proof_wrapper']));stdout=ref(p['proof_stdout']).read_text()
assert result['status']=='recipe_stopped_no_retry'and not result['automatic_retry_performed']and not result['acceptance_promotion_performed']
assert [s['name']for s in result['stages']]==['source','controls']and result['stage_evidence'][-1]['receipt']is None
assert wr['status']=='single_recipe_helper_terminal'and wr['stage']=='proof'and wr['helper_exit_code']==1 and wr['helper_reaped']and wr['remaining_helper_group']==[]
assert wr['helper_group_readback_error']is None and wr['exception']is None and not wr['stop_forwarded_to_exact_helper']and wr['raw_checkpoint_absent']
assert not wr['automatic_retry_performed']and not wr['acceptance_promotion_performed']
assert wr['stdoutstderr']==str(ref(p['proof_stdout']))and wr['stdoutstderr_sha256']==p['proof_stdout']['sha256']
assert wr['command'][1]==str(ref(p['proof_runner']))and wr['command'][3]==p['proof_proposal']['sha256']
assert "initial=host();assert initial['actual_free_kib']>=6291456"in stdout
assert "AssertionError: {'actual_free_kib': 6134032, 'pressure_free_percent': 83}"in stdout
assert all(not Path(f).exists()for f in p['required_absent'])
assert q['overrides']['request_directory']in p['required_absent']and q['overrides']['new_session_directory']in p['required_absent']
assert q['limits']==dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
runner=ref(p['proof_runner']).read_text();assert runner.index("initial=host();assert initial['actual_free_kib']>=6291456")<runner.index('Q.mkdir(parents=True)')<runner.index("fd=os.open(OD/'queue'")
v=ref(p['validator']);spec=importlib.util.spec_from_file_location('preserved_recipe_validator',v);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
sr=m.source_actual(recipe,ref(p['source_receipt']),ref(p['source_wrapper']));cr=m.controls_actual(recipe,ref(p['source_receipt']),ref(p['controls_receipt']),ref(p['controls_wrapper']))
assert sr==load(ref(p['actual_source_review']))and cr==load(ref(p['actual_controls_review']))
t=Path(tempfile.mkdtemp(prefix='conleche-promise-prelaunch10-preservation-'));b=t/'current.json'
r=subprocess.run([sys.executable,str(ref(p['current_boundary_reviewer'])),'--output',str(b)],capture_output=True,text=True,timeout=120)
assert r.returncode==0,(r.stdout,r.stderr);assert sha(b)==p['current_boundary_expected']['sha256']
boundary=load(b);assert boundary['native_count']==14 and boundary['linux_terminal_count']==48 and len(boundary['complete_failed_request_chain'])==9 and boundary['no_unreviewed_trailing_log']
assert all(not Path(f).exists()for f in p['required_absent'])
d=dict(status='prelaunch10_preserved_no_request_nine_failures_unchanged',plan_sha256=sha(P),reviewer_sha256=sha(__file__),recipe_result_sha256=p['recipe_result']['sha256'],proof_wrapper_sha256=p['proof_wrapper']['sha256'],proof_stdout_sha256=p['proof_stdout']['sha256'],prelaunch_observation=p['observed_preflight'],proof_request_not_created=True,proof_initializer_not_executed=True,no_new_parent=True,raw_proof_receipt_absent=True,source_artifacts_revalidated=sr,controls_artifacts_revalidated=cr,native_live=14,linux_terminal_historical=48,executed_failed_requests=9,current_boundary_report_sha256=sha(b),current3731_log_sha256=boundary['current3731_log_sha256'],current_boundary_unchanged=True,old_sources_controls_proposals_and_guards_unchanged=True,no_compiler_proof_fifo_signal_or_parent_action=True)
with out.open('x')as f:json.dump(d,f,indent=2);f.write('\n')
print(json.dumps(dict(status=d['status'],report=str(out),sha256=sha(out)),indent=2))
