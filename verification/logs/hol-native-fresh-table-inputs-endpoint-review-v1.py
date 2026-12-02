"""Independent read-only check of the actual one-fresh-theorem endpoint.
No compiler, proof, FIFO, signal or parent command is performed."""
from pathlib import Path
import argparse,hashlib,json,subprocess
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def load(p):return json.loads(Path(p).read_text())
def run(cmd,timeout=120):return json.loads(subprocess.check_output(cmd,text=True,timeout=timeout))
ap=argparse.ArgumentParser();ap.add_argument('--checkpoint',required=True);ap.add_argument('--checkpoint-sha256',required=True);ap.add_argument('--output');a=ap.parse_args()
P=L/'hol-native-fresh-table-inputs-proof-proposal-v1.json';assert sha(P)=='ffba0f8ce1b290e5801f362567c6327a28011923754c102c8c80b3860bd14b63';p=load(P)
C=Path(a.checkpoint);assert sha(C)==a.checkpoint_sha256;c=load(C);assert c['proposal_sha256']==sha(P)
assert c['status']=='native_fresh_table_inputs_proof_ready_pending_independent_review'
assert c['new_parent_retained']and c['child_actual_exit_verified']and c['old_parent_never_signalled']and c['linux_parents_untouched']
assert c['guard_stop']is None and c['exception']is None and c['cleanup']==[]
assert c['closed_exports']==1 and c['source_axioms']==3 and c['limits']==p['limits']and c['new_baseline_units']==p['expected_baseline_units']and len(c['new_baseline_units'])==434
# Exact retrospective derivatives remove only absence assertions superseded by
# the actual receipt, queue-boundary and live-idle checks below.
ca=L/'hol-native-fresh-table-inputs-controls-endpoint-artifact-review-v1.py';assert sha(ca)=='2ec2bd9510f3a6d97fa193e59069deebf9d66d4daf9bf753be02a97cccdc9f22'
line="for d in [plan['request_directory'],plan['new_session_directory']]:assert not Path(d).exists()";comment='# Actual request/session directories now checked by the endpoint receipt and idle verifier.'
assert ca.read_text()==(L/'hol-native-fresh-table-inputs-controls-artifact-review-v1.py').read_text().replace(line,comment)
static_path=L/'hol-native-fresh-table-inputs-proof-artifact-review-v1.py';assert sha(static_path)=='52ac93beb49e87aff7710bce2c86c694a9d9b38299f16ad76d5f7886016fadc8'
expected=(L/'hol-native-fresh-table-inputs-proof-static-review-v1.py').read_text().replace('hol-native-fresh-table-inputs-controls-artifact-review-v1.py',ca.name).replace('1c6f9b98d28d31445e4759cbe78d1d3cdde21c59fca5b5d4e6214346a6ff111f',sha(ca)).replace(line,comment).replace("for directory in [p['request_directory'],p['new_session_directory']]:assert not Path(directory).exists()",'# Actual request/session directories now checked by receipt and idle verifier.').replace('first_fresh_table_input_proof_static_review_passed_no_request','first_fresh_table_input_retrospective_artifact_review_passed')
assert static_path.read_text()==expected
static=run([p['python'],str(static_path),'--skip-live-parent-readback'],240)
assert static['pins']==3218 and static['objects']==5 and static['fresh_source_proof_units']==1 and static['fresh_tactic_helper_units']==1 and static['expected_exports']==1 and static['self_import_crc_comparisons']==3620
assert static['direct_hypotheses_and_frees_audit']and static['exact_three_axiom_audit']and static['three_control_compiler_exits_and_reaps_verified']and static['historical_fresh_markers']==0
idle_path=L/'hol-native-fresh-table-inputs-idle-v1.py';assert sha(idle_path)=='eca55e1ee9abb06b102899d51463736c43c6b3f32af94ddd7988c077fc0cb612'
idle=run([p['python'],str(idle_path),'--checkpoint',str(C),'--checkpoint-sha256',sha(C)],60);assert idle['new_parent']==c['new_parent_identity']and idle['old_parent']==p['old_parent_identity']and idle['baseline_units']==434
ledger=Path(c['export_ledger']);assert sha(ledger)==c['export_ledger_sha256']
free_path=L/'hol-native-fresh-table-inputs-export-free-variable-review-v1.py';assert sha(free_path)=='5f2e941176e65b72c514ad6a4ff09e761453e5f04cab33b7a1fb3206f63c1703'
assert free_path.read_text()==(L/'hol-native-static-fourth32-export-free-variable-review-v1.py').read_text().replace('len(data)==171','len(data)==1').replace("'export_count':171","'export_count':1")
free=run([p['python'],str(free_path),'--ledger',str(ledger),'--ledger-sha256',sha(ledger)],30);assert free['export_count']==1 and free['nonclosed_exports']==[]and free['pure_decoder_regression_cases']==11 and [x['name']for x in free['exports']]==p['expected_exports']
request=Path(p['request_directory'])/'request.txt';expected=('\t'.join(p['load_objects'])+'\n').encode();assert request.read_bytes()==expected and len(expected)==848 and sha(request)==c['request_sha256']==p['request_sha256']
write=c['request_write_state'];assert c['request_frame_complete']and write['offset']==c['request_bytes']==848
position=0
for x in write['calls']:assert x['offset']==position and 0<=x['count']<=x['requested']<=c['pipe_buf'];position+=x['count']
assert position==848
for event in write['events']:assert event['event']in ['EAGAIN','EINTR']and 0<=event['offset']<848
assert c['acknowledged_identity']==c['child_identity']
initial=c['initial_host_sample'];assert initial['actual_free_kib']>=6291456 and initial['pressure_free_percent']>=20
samples=c['samples'];assert samples and all(x['seconds']<=c['elapsed_seconds']for x in samples)and all(x['seconds']<=y['seconds']for x,y in zip(samples,samples[1:]))
peak=max(x['new_groups_rss_kib']for x in samples);minimum_free=min([initial['actual_free_kib']]+[x['host']['actual_free_kib']for x in samples]);minimum_percent=min([initial['pressure_free_percent']]+[x['host']['pressure_free_percent']for x in samples])
assert peak==c['peak_new_groups_rss_kib']<=1048576 and minimum_free==c['minimum_actual_free_kib']>=2097152 and minimum_percent==c['minimum_pressure_free_percent']>=20 and c['elapsed_seconds']<180
result=dict(status='native_fresh_table_inputs_endpoint_read_only_recheck_passed',proposal_sha256=sha(P),checkpoint_sha256=sha(C),reviewer_sha256=sha(__file__),idle_verifier_sha256=sha(idle_path),raw_free_decoder_sha256=sha(free_path),exact_pins=3218,fresh_source_proof_units=1,fresh_tactic_helper_units=1,old_proof_replayed_units=0,loaded_objects=5,ordered_closed_exports=1,baseline_units=434,source_axioms=3,static_review=static,idle=idle,raw_free_variable_review=free,complete_write_ledger=write,elapsed_seconds=c['elapsed_seconds'],initial_host_sample=initial,peak_group_rss_kib=peak,minimum_actual_free_kib=minimum_free,minimum_pressure_free_percent=minimum_percent,active_uninitialized_controller_units=p['new_parent_uninitialized_globals_for_future_admission'],retention='All48Linux and thirteen native parents retained; full61 identity check is separately supplied.',limitations=p['scope'],read_only=True)
s=json.dumps(result,indent=2)+'\n'
if a.output:q=Path(a.output);assert not q.exists();q.write_text(s)
print(s,end='')
