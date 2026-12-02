"""Independent read-only actual three-theorem table-model endpoint review.
No compiler, HOL initializer, FIFO content access, signal or parent mutation.
"""
from pathlib import Path
import argparse,hashlib,json,subprocess,tempfile
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def load(p):return json.loads(Path(p).read_text())
def run(cmd,timeout=300):
 r=subprocess.run(cmd,capture_output=True,text=True,timeout=timeout)
 assert r.returncode==0,(r.stdout,r.stderr)
 return json.loads(r.stdout)
ap=argparse.ArgumentParser();ap.add_argument('--checkpoint',required=True);ap.add_argument('--checkpoint-sha256',required=True);ap.add_argument('--output',required=True);a=ap.parse_args();out=Path(a.output);assert not out.exists()
P=L/'hol-native-table-model-proof-proposal-v3.json';assert sha(P)=='cc5a9dfae0a3b0a89840b3cf815d4c89442fe01a6bab3f7ddac129cd92a7dfb4';p=load(P)
C=Path(a.checkpoint);assert sha(C)==a.checkpoint_sha256=='1edd94ed85caf177241b3c85be71883a30683d4e98d1378e275b99bf7c5b3c50';c=load(C)
assert c['proposal_sha256']==sha(P) and c['status']=='native_table_model_proof_ready_pending_independent_review'
assert c['new_parent_retained']and c['child_actual_exit_verified']and c['old_parent_never_signalled']and c['linux_parents_untouched']
assert c['guard_stop']is None and c['exception']is None and c['cleanup']==[]
assert c['closed_exports']==3 and c['source_axioms']==3 and c['limits']==p['limits'] and c['new_baseline_units']==p['expected_baseline_units'] and len(c['new_baseline_units'])==438
assert c['native_retained_before_request']==13 and c['linux_terminal_historical']==48 and not c['linux_liveness_or_restoration_claim']
M=L/'hol-native-table-model-endpoint-derivatives-v1.json';assert sha(M)=='ff3ff8d4b606df37fe4a9178b483465658a562db7ae32b744ddefafa92810550';m=load(M)
assert m['checkpoint_sha256']==sha(C)
for path,e in m['archive'].items():
 assert sha(path)==e['sha256'] and sha(e['source'])==e['sha256']
for d in m['derivatives']:
 assert sha(d['original'])==d['original_sha256'];s=Path(d['original']).read_text()
 for r in d['replacements']:
  assert s.count(r['before'])==r['count'];s=s.replace(r['before'],r['after'])
 assert Path(d['derived']).read_text()==s and sha(d['derived'])==d['derived_sha256']
T=Path(tempfile.mkdtemp(prefix='conleche-table-model-endpoint-'));static_path=L/'hol-native-table-model-proof-artifact-review-v1.py';static_output=T/'static.json'
assert sha(static_path)=='2c7a884e6b7e0fe6814f9d48226254e54e6d0eaf3ea9a474ea11e18d33810134'
run([p['python'],str(static_path),'--output',str(static_output)],600);static=load(static_output)
assert static['pins']==3318 and static['objects']==4 and static['expected_exports']==3 and static['self_import_crc_comparisons']==3504
assert static['direct_hyp_and_frees_audit_and_exact3axioms'] and static['three_actual_control_exits_reaps_verified'] and static['historical_fresh_markers']==0
idle_path=L/'hol-native-table-model-idle-v1.py';assert sha(idle_path)=='5f4c3fdc289fa7d8dee22a6f61db944ac74e238930f21255cd24b2eedce14941'
idle=run([p['python'],str(idle_path),'--checkpoint',str(C),'--checkpoint-sha256',sha(C)],120)
assert idle['new_parent']==c['new_parent_identity']and idle['old_parent']==p['old_parent_identity']and idle['baseline_units']==438 and idle['closed_exports']==3
ledger=Path(c['export_ledger']);assert sha(ledger)==c['export_ledger_sha256']
free_path=L/'hol-native-table-model-export-free-variable-review-v1.py';assert sha(free_path)=='043332b07845f36c97689da39f14d5e37d3c7b50eb4f370a9eaec0ab9019259a'
free=run([p['python'],str(free_path),'--ledger',str(ledger),'--ledger-sha256',sha(ledger)],30)
assert free['export_count']==3 and free['nonclosed_exports']==[]and free['pure_decoder_regression_cases']==11 and [x['name']for x in free['exports']]==p['expected_exports']
request=Path(p['request_directory'])/'request.txt';expected=('\t'.join(p['load_objects'])+'\n').encode()
assert request.read_bytes()==expected and len(expected)==632 and sha(request)==c['request_sha256']==p['request_sha256']
write=c['request_write_state'];assert c['request_frame_complete']and write['offset']==c['request_bytes']==632
position=0
for x in write['calls']:
 assert x['offset']==position and 0<=x['count']<=x['requested']<=c['pipe_buf'];position+=x['count']
assert position==632
for event in write['events']:assert event['event']in ['EAGAIN','EINTR']and 0<=event['offset']<632
assert c['acknowledged_identity']==c['child_identity']
initial=c['initial_host_sample'];assert initial['actual_free_kib']>=6291456 and initial['pressure_free_percent']>=20
samples=c['samples'];assert samples and all(x['seconds']<=c['elapsed_seconds']for x in samples)and all(x['seconds']<=y['seconds']for x,y in zip(samples,samples[1:]))
peak=max(x['new_groups_rss_kib']for x in samples);minimum_free=min([initial['actual_free_kib']]+[x['host']['actual_free_kib']for x in samples]);minimum_percent=min([initial['pressure_free_percent']]+[x['host']['pressure_free_percent']for x in samples])
assert peak==c['peak_new_groups_rss_kib']<=1048576 and minimum_free==c['minimum_actual_free_kib']>=2097152 and minimum_percent==c['minimum_pressure_free_percent']>=20 and c['elapsed_seconds']<180
parents_path=L/'hol-native-table-model-retained-parents-review-v1.py';assert sha(parents_path)=='de156e431f833804f27ad72dedb7ee3b27328de6588458ca8c68e91f4917a225'
parents_output=T/'current14.json';run([p['python'],str(parents_path),'--output',str(parents_output)],300);parents=load(parents_output)
assert parents['native_count']==14 and parents['linux_terminal_historical_count']==48 and not parents['linux_live_claim']
assert parents['new_table_boundary']==idle
result=dict(status='native_table_model_three_fresh_proofs_endpoint_read_only_recheck_passed',proposal_sha256=sha(P),checkpoint_sha256=sha(C),reviewer_sha256=sha(__file__),derivatives_manifest_sha256=sha(M),exact_pins=3318,fresh_source_proof_units=1,old_proofs_replayed_units=0,loaded_objects=4,ordered_closed_exports=3,baseline_units=438,source_axioms=3,static_review=static,idle=idle,raw_free_variable_review=free,complete_write_ledger=write,elapsed_seconds=c['elapsed_seconds'],initial_host_sample=initial,peak_group_rss_kib=peak,minimum_actual_free_kib=minimum_free,minimum_pressure_free_percent=minimum_percent,current_parent_review=parents,current_parent_review_sha256=sha(parents_output),active_uninitialized_controller_units=p['new_parent_uninitialized_globals_for_future_admission'],retention='14 exact native parents live and idle;48 Linux identities terminal historical after incident, no restoration or continuity claim.',scope=p['scope'],read_only=True,independent_root_acceptance_and_save_pending=True)
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(status=result['status'],output=str(out),sha256=sha(out)),indent=2))
