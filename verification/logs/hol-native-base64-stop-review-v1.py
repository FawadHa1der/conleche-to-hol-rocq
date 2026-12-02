"""Read-only stop audit. No proof acceptance, FIFO write or process signal."""
from pathlib import Path
import hashlib,json,re,subprocess
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for x in iter(lambda:f.read(1048576),b''):h.update(x)
 return h.hexdigest()
C=L/'hol-native-base64-warm-attempt2-checkpoint.json';assert sha(C)=='8e701bce99049ac2a20e0e4d821f35d80b5561521d5430ac315239fce7b40981';c=json.loads(C.read_text())
P=L/'hol-native-base64-warm-proposal-v2.json';assert sha(P)==c['proposal_sha256'];p=json.loads(P.read_text())
log=L/'hol-native-base64-warm-attempt2.log';assert sha(log)==c['target_log_sha256'];t=log.read_text()
assert c['request_sent']and c['child_acknowledged']and c['new_parent_retained']is False
assert c['status']=='native_base64_warm_failed_or_guarded'and c['remaining_authenticated_new_processes']==[]and not c['old_active_file_exists']
assert c['guard_stop']['host']['actual_free_kib']==2066192<2097152
assert c['guard_stop']['new_groups_rss_kib']==36048<1048576
state=c['request_write_state'];assert state['offset']==c['request_bytes']==9348 and state['events']==[]
off=0
for item in state['calls']:
 assert item['offset']==off and 0<item['count']<=item['requested']<=c['pipe_buf'];off+=item['count']
assert off==9348 and len(state['calls'])==19
child=c['child_identity'];assert child['pid']==child['pgid']==42041
assert c['cleanup']==[dict(identity=child,signal='SIGTERM')]and c['discovery_errors']==[]
assert t.endswith('[NATIVE BASE32 CHILD SIGNAL] -11\n[NATIVE BASE32 READY]\n')
assert t.count('[NATIVE BASE32 READY]')==1 and '[NATIVE BASE32 PASS]'not in t and '[NATIVE BASE64 EXPORT AUDIT PASS]'not in t
assert '[NATIVE BASE64 SERVER STARTED]'not in t
m=json.loads((L/'hol-native-base64-metadata-v2.json').read_text());expected=[];perunit=[];pos=-1;missing=False
for e in m['exports']:
 count=0
 for name in e['names']:
  marker=e['marker']+name+e['marker_suffix'];hits=t.count(marker)
  assert hits in [0,1]
  if hits:
   assert not missing and t.index(marker)>pos;pos=t.index(marker);count+=1;expected.append(name)
  else:missing=True
 if count:perunit.append(dict(unit=e['unit'],observed_exports=count,expected_exports=len(e['names']),all_original_markers_seen=count==len(e['names'])))
assert len(expected)==t.count('VERIFIED]')
D=Path(p['old_session_directory']);assert (D/'session.log').read_bytes()[c['old_log_offset']:]==log.read_bytes()
assert sha(D/'session.log')==sha(L/'hol-native-base32-session-after-attempt2-v1.log')
base=json.loads((L/'hol-native-base32-warm-attempt1-checkpoint.json').read_text());assert sha(D/'baseline-units.txt')==base['baseline_sha256']and len((D/'baseline-units.txt').read_text().splitlines())==118
assert not(D/'active.pid').exists()
raw=subprocess.check_output(['/bin/ps','-axo','pid=,ppid=,pgid=,state='],text=True,timeout=10);rows=[s.split()for s in raw.splitlines()]
assert not any(int(s[0])==42041 or int(s[2])==42041 or int(s[1])==76030 for s in rows)
group=[s for s in rows if int(s[2])==76030];assert len(group)==1 and int(group[0][0])==76030 and group[0][3].startswith('S')
old=p['old_parent_identity'];assert subprocess.check_output(['/bin/ps','-p','76030','-o','lstart='],text=True,timeout=10).strip()==old['start_lstart']
assert subprocess.check_output(['/bin/ps','-p','76030','-o','command='],text=True,timeout=10).strip()==old['command']
q={'status':'guarded_stop_verified_no_new_proof_endpoint','checkpoint_sha256':sha(C),'target_log_sha256':sha(log),'parent_identity':old,'parent_baseline_units_unchanged':118,'previously_accepted_original_modules':54,'newly_accepted_modules':0,'newly_accepted_exports':0,'observed_original_export_markers_only':len(expected),'observed_module_prefix':perunit,'writer':state,'temporary_child_absent':42041,'old_queue_complete_frame_failure_then_ready':True,'initial_host':c['initial_host_sample'],'guard_stop':c['guard_stop'],'elapsed_seconds':c['elapsed_seconds'],'peak_new_group_rss_kib':c['peak_new_groups_rss_kib'],'minimum_actual_free_kib':c['minimum_actual_free_kib'],'time_series':[{'seconds':s['seconds'],'free_kib':s['host']['actual_free_kib'],'rss_kib':s['new_groups_rss_kib']}for s in c['samples']],'limit':'Observed original VERIFIED markers are not a successful419-export audit or accepted warm endpoint; complete writer fixes framing only, not host memory availability.','read_only':True}
print(json.dumps(q,indent=2))
