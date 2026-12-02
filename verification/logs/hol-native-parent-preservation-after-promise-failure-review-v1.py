"""Read-only native13 authentication and terminal Linux48 archive/provider review.
No Docker, compiler, proof, FIFO access, signal, or parent restoration.
The native identity/idle/baseline loop is copied exactly from the sealed prior reviewer.
"""
from pathlib import Path
import argparse,hashlib,json,subprocess,stat,datetime
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);opts=ap.parse_args();out=Path(opts.output);assert not out.exists()
P=L/'hol-native-parent-preservation-after-container-exit-plan-v1.json'
assert sha(P)=='155b3ab0044392a8e25afe608ceac17a9fc4a1aaa53a025a0c04968e071d0b0c'
plan=json.loads(P.read_text());A=Path(plan['historical_archive']);assert sha(A)==plan['historical_archive_sha256'];archive=json.loads(A.read_text())
for e in archive['files']:
 assert sha(e['path'])==e['sha256'] and Path(e['path']).read_text()==e['text']
I=Path(plan['incident']);assert sha(I)==plan['incident_sha256'];incident=json.loads(I.read_text());state=incident['state_before_restart']
assert state['Status']=='exited' and not state['Running'] and state['Pid']==0 and state['ExitCode']==137
assert state['FinishedAt']=='2026-12-02T21:00:29.556929222Z'
original=Path(plan['original61_manifest']);assert sha(original)==plan['original61_manifest_sha256'];j=json.loads(original.read_text())
assert j['native_parents']==plan['native_expected'] and len(j['native_parents'])==13
inventory=R/j['linux_original_inventory'];assert sha(inventory)==j['linux_original_inventory_sha256'];linux=json.loads(inventory.read_text())
assert len(linux['parents'])==len(plan['linux_terminal'])==48 and incident['container_id'].startswith(j['container'])
for old,e in zip(linux['parents'],plan['linux_terminal']):
 assert (e['pid'],e['start_ticks'],e['historical_command'])==(old['pid'],old['start_ticks'],old['command'])
 assert e['last_accepted_receipt']==old['preferred_accepted_receipt'] and e['historical_pid_files']==old['pid_files']
 assert e['status']=='terminal_historical_identity_container_exited' and e['termination_no_later_than']==state['FinishedAt'] and not e['continuity_restored']
oldreview=Path(plan['exact_native_check_source']);assert sha(oldreview)==plan['exact_native_check_source_sha256']
oldbody=oldreview.read_text().split('# The stdin program below')[0];oldbody=oldbody[oldbody.index('raw=subprocess.check_output'):]
selftext=Path(__file__).read_text();assert selftext.split('# EXACT_NATIVE_BODY_BEGIN\n',1)[1].split('# EXACT_NATIVE_BODY_END\n',1)[0]==oldbody
# EXACT_NATIVE_BODY_BEGIN
raw=subprocess.check_output(['/bin/ps','-axo','pid=,ppid=,pgid=,rss=,state=,comm='],text=True,timeout=10)
rows=[dict(pid=int(s[0]),ppid=int(s[1]),pgid=int(s[2]),rss_kib=int(s[3]),state=s[4],command=s[5])for line in raw.splitlines()if len(s:=line.split(None,5))==6]
native=[]
for e in j['native_parents']:
 d=e['identity'];pid=d['pid'];D=Path(e['session_directory'])
 group=[x for x in rows if x['pgid']==d['pgid']]
 assert len(group)==1 and group[0]['pid']==pid and group[0]['state'].startswith('S'),group
 assert not any(x['ppid']==pid for x in rows)
 actual=dict(pid=pid,pgid=d['pgid'],start_lstart=subprocess.check_output(['/bin/ps','-p',str(pid),'-o','lstart='],text=True,timeout=10).strip(),command=subprocess.check_output(['/bin/ps','-p',str(pid),'-o','command='],text=True,timeout=10).strip())
 assert actual==d
 assert (D/'server.pid').read_text()==str(pid)+'\n' and not(D/'active.pid').exists()
 assert stat.S_ISFIFO((D/'queue').stat().st_mode)
 assert sha(D/'baseline-units.txt')==e['baseline_sha256'] and len((D/'baseline-units.txt').read_text().splitlines())==e['baseline_units']
 native.append(dict(identity=actual,baseline_units=e['baseline_units'],idle_group=True,no_children=True,no_active_file=True))
# EXACT_NATIVE_BODY_END
C=Path(plan['unchanged_controls_proposal']);assert sha(C)==plan['unchanged_controls_proposal_sha256'];controls=json.loads(C.read_text())
assert sha(plan['unchanged_controls_builder'])==plan['unchanged_controls_builder_sha256']==controls['builder_sha256']
assert controls['limits']==plan['compile_limits']==dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
for p,h in controls['pinned_files'].items():assert sha(p)==h,('changed artifact',p)
assert len(controls['pinned_files'])==3213
proofpath=Path(plan['preserved_native_proof_guard_reference']);assert sha(proofpath)==plan['preserved_native_proof_guard_reference_sha256'];proof=json.loads(proofpath.read_text())
assert proof['limits']==plan['native_proof_guard_reference']==dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
receipts=plan['linux_artifact_requirement']['preferred_receipts']
for e in receipts:assert sha(e['path'])==e['sha256']
selected=next(e for e in j['native_parents']if e['identity']['pid']==3731)
assert selected['identity']==controls['parent_identity']==plan['native_provider_requirement']['selected_identity']
assert selected['baseline_units']==429
baseline=Path(selected['session_directory'])/'baseline-units.txt';units=baseline.read_text().splitlines()
assert set(plan['native_provider_requirement']['required_initialized_and_quotation_units'])<=set(units)
assert not Path(controls['build_directory']).exists()
controlplan=json.loads(Path(controls['control_plan']).read_text())
# The old absence condition is superseded only by the exact reviewed failed-request boundary.
failed_reviewer=L/'hol-native-promise-protocol-proof-attempt1-boundary-review-v1.py'
assert sha(failed_reviewer)=='76f5fe8565e770168248c88006787fc5bacc6906a6f76a535dd62f798db41193'
failed_expected=L/'hol-native-promise-protocol-proof-attempt1-boundary-review-parser-v1.json'
assert sha(failed_expected)=='67a0ceb3fa72443d9815db1662e0582e6a80b555b5c165a0a005386066b56dfb'
failed_output=out.with_name(out.name+'.failed-boundary.json')
failed_run=subprocess.run(['python3',str(failed_reviewer),'--output',str(failed_output)],capture_output=True,text=True,timeout=240)
assert failed_run.returncode==0,(failed_run.stdout,failed_run.stderr)
assert sha(failed_output)==sha(failed_expected)
failed=json.loads(failed_output.read_text())
assert failed['native_count']==13 and failed['linux_terminal_count']==48 and not failed['new_parent_created']
assert failed['no_partial_queue_frame']and failed['authenticated_child_group_absent']and failed['old_parent_ready']and failed['accepted_exports']==0

# A second exact native scan closes the read-only interval after the artifact reads.
raw2=subprocess.check_output(['/bin/ps','-axo','pid=,ppid=,pgid=,rss=,state=,comm='],text=True,timeout=10)
rows2=[dict(pid=int(s[0]),ppid=int(s[1]),pgid=int(s[2]),rss_kib=int(s[3]),state=s[4],command=s[5])for line in raw2.splitlines()if len(s:=line.split(None,5))==6]
for e in j['native_parents']:
 d=e['identity'];pid=d['pid'];D=Path(e['session_directory']);g=[x for x in rows2 if x['pgid']==d['pgid']]
 assert len(g)==1 and g[0]['pid']==pid and g[0]['state'].startswith('S') and not any(x['ppid']==pid for x in rows2)
 assert subprocess.check_output(['/bin/ps','-p',str(pid),'-o','lstart='],text=True,timeout=10).strip()==d['start_lstart']
 assert subprocess.check_output(['/bin/ps','-p',str(pid),'-o','command='],text=True,timeout=10).strip()==d['command']
 assert (D/'server.pid').read_text()==str(pid)+'\n' and not(D/'active.pid').exists() and stat.S_ISFIFO((D/'queue').stat().st_mode)
 assert sha(D/'baseline-units.txt')==e['baseline_sha256']
result=dict(status='exact13_native_48_terminal_and_recorded_failed_promise_boundary_passed',plan_sha256=sha(P),reviewer_sha256=sha(__file__),historical_archive_sha256=sha(A),incident_sha256=sha(I),
 native_parents=native,native_count=13,native_second_identity_idle_scan_passed=True,linux_terminal_count=48,linux_live_count_claimed=0,linux_live_count_is_not_a_new_proc_scan=True,old61_manifest_unchanged=True,
 all3213_host_artifacts_rehashed=True,linux_historical_receipts_rehashed=len(receipts),selected_baseline3731_429_unchanged=True,compile_guards=controls['limits'],proof_guard_reference=proof['limits'],
 no_live_HOL_state_query_or_new_theorem_claim=True,no_compiler_proof_fifo_signal_daemon_container_or_parent_action=True, review_does_not_grant_compilation=True,
 failed_request_boundary_sha256=sha(failed_output),failed_request_reviewer_sha256=sha(failed_reviewer),
 superseded_absence_replaced_only_by_exact_recorded_failure=True,failed_child35793_reaped=True,no14thparent_created=True)
assert not out.exists();out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(status=result['status'],report=str(out),sha256=sha(out)),indent=2))
