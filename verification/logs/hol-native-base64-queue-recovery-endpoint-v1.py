"""Read-only recovery endpoint audit; sends no FIFO request or process signal."""
from pathlib import Path
import hashlib,json,subprocess
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
P=L/'hol-native-base64-queue-recovery-proposal-v2.json';assert sha(P)=='a178ca3b7ff8dfe64bb2eda950792f26ed278a835adcb0afcb71b60dc2e2979b'
d=json.loads(P.read_text());assert sha(d['runner'])==d['runner_sha256']
for p,h in d['pinned_files'].items():assert sha(p)==h,p
C=L/'hol-native-base64-queue-recovery-attempt1-checkpoint.json';assert sha(C)=='cf74cdd06375ef4e18a6e995add249ae131c745179ebea80ae4a1e0d3de608c9'
c=json.loads(C.read_text());assert c['status']=='no_proof_queue_recovery_ready_pending_independent_review'
assert c['proposal_sha256']==sha(P)and c['parent_identity']==d['parent_identity']
assert c['queue_clean']and c['actual_child_exit_verified']and c['ack_never_written']and c['proof_modules_loaded']is False
assert c['guard_stop']is None and c['exception']is None and c['remaining_authenticated_child']is None and not c['old_active_file_exists']
assert c['retained_parents_never_signalled']and c['all_linux_parents_untouched']
assert c['bytes_written']==c['suffix_bytes']==74 and c['write_calls']==[dict(offset=0,count=74)]
assert c['elapsed_seconds']<=30 and c['peak_child_rss_kib']<=1048576 and c['minimum_actual_free_kib']>=2097152 and c['minimum_pressure_free_percent']>=20
child=c['child_identity'];assert child['pid']==child['pgid']==38202 and child['pid']not in d['retained_native_pids']
assert c['signals']==[dict(identity=child,signal='SIGTERM',reason='abort framed no-proof recovery child without ACK',scope='new_child_group')]
O=Path(d['recovery_directory']);assert sha(O/'checkpoint.json')==sha(C)
log=L/'hol-native-base64-queue-recovery-attempt1.log';assert sha(log)==c['recovery_log_sha256']==sha(O/'recovery.log')
# OCaml's portable Unix signal identifier for SIGTERM is -11. No successful
# target or proof marker occurred; parent waitpid then returned to one READY.
assert log.read_bytes()==b'[NATIVE BASE32 CHILD SIGNAL] -11\n[NATIVE BASE32 READY]\n'
D=Path(d['parent_session_directory']);before=(D/'session.log').read_bytes()[:c['old_log_offset']];after=(D/'session.log').read_bytes()[c['old_log_offset']:]
assert hashlib.sha256(before).hexdigest()==d['parent_log_before_sha256']and after==log.read_bytes()
assert sha(D/'session.log')==sha(L/'hol-native-base32-session-after-recovery-v1.log')=='5c1aa12a81d6856af9cf6b0b1be38a6d10c350636fbe4a8af182cb06e6f861cc'
assert sha(D/'baseline-units.txt')==c['baseline_sha256']==d['baseline_sha256']
assert len((D/'baseline-units.txt').read_text().splitlines())==118
Q=Path(d['failed_request_directory']);marker=Q/'child-identity.txt'
assert sha(marker)==sha(L/'hol-native-base64-recovery-child-identity-v1.txt')=='b77698f52189f3ae15e52565ff0dd69374d52031749fd958c32b5ec229126fc0'
assert marker.read_text().splitlines()==['38202','76030','expected_pgid=38202',d['admission_nonce']]
assert not(D/'active.pid').exists()
raw=subprocess.check_output(['/bin/ps','-axo','pid=,ppid=,pgid='],text=True,timeout=10)
rows=[tuple(map(int,s.split()))for s in raw.splitlines()]
assert not any(p==38202 or g==38202 for p,pp,g in rows)
assert not any(pp==76030 for p,pp,g in rows)
assert [p for p,pp,g in rows if g==76030]==[76030]
old=d['parent_identity'];born=subprocess.check_output(['/bin/ps','-p','76030','-o','lstart='],text=True,timeout=10).strip();cmd=subprocess.check_output(['/bin/ps','-p','76030','-o','command='],text=True,timeout=10).strip()
assert born==old['start_lstart']and cmd==old['command']
# Existing read-only verifier checks all three exact retained native identities.
base=json.loads((L/'hol-native-base64-warm-proposal-v1.json').read_text())
r=subprocess.run([base['python'],base['old_idle_verifier'],'--checkpoint',base['old_checkpoint'],'--checkpoint-sha256',base['old_checkpoint_sha256']],capture_output=True,text=True,timeout=30)
assert r.returncode==0,(r.stdout,r.stderr)
print(json.dumps(dict(status='independent_no_proof_queue_recovery_endpoint_verified',pinned_files=len(d['pinned_files']),baseline_units=118,parent=old,temporary_child_absent=38202,proof_modules_loaded=0,ack_never_written=True,all_retained_parent_check=r.stdout)))
