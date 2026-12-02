"""Prepared exact56 successful-endpoint verifier; no successful endpoint is
claimed by this source. It requires a separately supplied actual receipt hash.
Read-only: no compiler, HOL, FIFO, signal or parent command is performed.
"""
from pathlib import Path
import argparse,hashlib,json,subprocess,tempfile
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
ap=argparse.ArgumentParser();ap.add_argument('--checkpoint',required=True);ap.add_argument('--checkpoint-sha256',required=True);ap.add_argument('--output');a=ap.parse_args()
P=L/'hol-native-checked-parts56-warm-proposal-v1.json';assert sha(P)=='5aa49ae14ee62f73f61bfb6f902d8e968208506f096e2391ec7ef21b6120dec2';p=json.loads(P.read_text())
C=Path(a.checkpoint);assert sha(C)==a.checkpoint_sha256;c=json.loads(C.read_text());assert c['proposal_sha256']==sha(P)
assert c['status']=='native_checked_parts56_warm_ready_pending_independent_review'
assert c['new_parent_retained'] and c['child_actual_exit_verified'] and c['old_parent_never_signalled'] and c['linux_parents_untouched']
assert c['guard_stop']is None and c['exception']is None and c['cleanup']==[]
assert c['closed_exports']==250 and c['source_axioms']==3 and c['limits']==p['limits']
assert c['new_baseline_units']==p['expected_baseline_units'] and len(c['new_baseline_units'])==282
static_path=L/'hol-native-checked-parts56-warm-static-review-v1.py';assert sha(static_path)=='444f940d67d882b7bf8d4ad7ee38e96d2076536d7a1895dd47911b518e2b8b16'
r=subprocess.run([p['python'],str(static_path)],check=True,capture_output=True,text=True,timeout=240);static=json.loads(r.stdout)
assert static['pins']==2135 and static['objects']==59 and static['original_artifacts']==168 and static['expected_exports']==250
assert static['direct_hypotheses_and_frees_audit'] and static['three_control_compiler_exits_and_reaps_verified']
idle_path=L/'hol-native-checked-parts56-idle-v1.py';assert sha(idle_path)=='a7cf075dce354101201f38697e054d29b9a2070b2fa36cf7648ac6a958a17df7'
r=subprocess.run([p['python'],str(idle_path),'--checkpoint',str(C),'--checkpoint-sha256',sha(C)],check=True,capture_output=True,text=True,timeout=60);idle=json.loads(r.stdout)
assert idle['new_parent']==c['new_parent_identity'] and idle['baseline_units']==282 and idle['old_parent']==p['old_parent_identity']
ledger=Path(c['export_ledger']);assert sha(ledger)==c['export_ledger_sha256']
free_path=L/'hol-native-checked-parts56-export-free-variable-review-v1.py';assert sha(free_path)=='e877993e4470bf70879bcf4bb388edf7e6e0ef935f8c8172ff2d9dfecbe0ed7a'
r=subprocess.run([p['python'],str(free_path),'--ledger',str(ledger),'--ledger-sha256',sha(ledger)],check=True,capture_output=True,text=True,timeout=30);free=json.loads(r.stdout)
assert free['export_count']==250 and free['nonclosed_exports']==[] and free['pure_decoder_regression_cases']==11
assert [x['name']for x in free['exports']]==p['expected_exports']
request=Path(p['request_directory'])/'request.txt';expected=('\t'.join(p['load_objects'])+'\n').encode()
assert request.read_bytes()==expected and len(expected)==8929 and sha(request)==c['request_sha256']==p['request_sha256']
write=c['request_write_state'];assert c['request_frame_complete'] and write['offset']==c['request_bytes']==8929
position=0
for x in write['calls']:
 assert x['offset']==position and 0<=x['count']<=x['requested']<=c['pipe_buf'];position+=x['count']
assert position==8929
for event in write['events']:assert event['event']in ['EAGAIN','EINTR'] and 0<=event['offset']<8929
assert c['acknowledged_identity']==c['child_identity']
initial=c['initial_host_sample'];assert initial['actual_free_kib']>=6291456 and initial['pressure_free_percent']>=20
samples=c['samples'];assert samples and all(x['seconds']<=c['elapsed_seconds']for x in samples)
assert all(x['seconds']<=y['seconds']for x,y in zip(samples,samples[1:]))
peak=max(x['new_groups_rss_kib']for x in samples);minimum_free=min([initial['actual_free_kib']]+[x['host']['actual_free_kib']for x in samples]);minimum_percent=min([initial['pressure_free_percent']]+[x['host']['pressure_free_percent']for x in samples])
assert peak==c['peak_new_groups_rss_kib']<=1048576 and minimum_free==c['minimum_actual_free_kib']>=2097152 and minimum_percent==c['minimum_pressure_free_percent']>=20 and c['elapsed_seconds']<180
result={'status':'native_checked_parts56_endpoint_read_only_recheck_passed','proposal_sha256':sha(P),'checkpoint_sha256':sha(C),'reviewer_sha256':sha(__file__),'idle_verifier_sha256':sha(idle_path),'raw_free_decoder_sha256':sha(free_path),'exact_pins':2135,'original_proof_units':56,'original_artifact_count':168,'loaded_objects':59,'ordered_closed_exports':250,'baseline_units':282,'source_axioms':3,'static_review':static,'idle':idle,'raw_free_variable_review':free,'complete_write_ledger':write,'elapsed_seconds':c['elapsed_seconds'],'initial_host_sample':initial,'peak_group_rss_kib':peak,'minimum_actual_free_kib':minimum_free,'minimum_pressure_free_percent':minimum_percent,'active_uninitialized_controller_units':p['new_parent_uninitialized_globals_for_future_admission'],'retention':'All48Linux and seven native parents retained; no parent mutation by this verifier.','limitations':p['scope'],'read_only':True}
s=json.dumps(result,indent=2)+'\n'
if a.output:
 dst=Path(a.output);assert not dst.exists();dst.write_text(s)
print(s,end='')
