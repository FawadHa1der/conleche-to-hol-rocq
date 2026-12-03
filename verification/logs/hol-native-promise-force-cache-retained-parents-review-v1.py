"""Read-only native15 authentication and terminal Linux48 archive/provider review.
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
# Original13 manifest/archive stays immutable; append only the already accepted table parent.
newplan=L/'hol-native-parent-preservation-after-promise-failure10-plan-v1.json'
assert sha(newplan)=='78463a2f8213897eebd47d1ae3c477b4044914f6e230453867904c7857c40012';nplan=json.loads(newplan.read_text())
manifest=Path(nplan['current14_manifest']['path']);assert sha(manifest)==nplan['current14_manifest']['sha256']=='327df85c3bfae9b1234dc1bbf922b5b18835b1c965a42cffe922b2eeb395b63f'
m14=json.loads(manifest.read_text());assert m14['native_parents'][:-1]==j['native_parents']and len(m14['native_parents'])==14
assert sha(nplan['prior_reviewer']['path'])==nplan['prior_reviewer']['sha256']=='3840860da889266e7c12d345cd9ad7fc424e580d7fdde3fbe262d85e44082431'
for entry in [nplan['historical_prior_current14_report'],nplan['historical_prior_failed_suffix_report'],nplan['preserved_previous_two_failure_plan'],nplan['preserved_previous_two_failure_reviewer'],nplan['preserved_previous_two_failure_report'],nplan['preserved_previous_three_failure_plan'],nplan['preserved_previous_three_failure_reviewer'],nplan['preserved_previous_three_failure_report'],nplan['preserved_previous_four_failure_plan'],nplan['preserved_previous_four_failure_reviewer'],nplan['preserved_previous_four_failure_report'],nplan['preserved_previous_five_failure_plan'],nplan['preserved_previous_five_failure_reviewer'],nplan['preserved_previous_five_failure_report'],nplan['preserved_previous_six_failure_plan'],nplan['preserved_previous_six_failure_reviewer'],nplan['preserved_previous_six_failure_report'],nplan['preserved_previous_seven_failure_plan'],nplan['preserved_previous_seven_failure_reviewer'],nplan['preserved_previous_seven_failure_report'],nplan['preserved_previous_eight_failure_plan'],nplan['preserved_previous_eight_failure_reviewer'],nplan['preserved_previous_eight_failure_report'],nplan['preserved_previous_nine_failure_plan'],nplan['preserved_previous_nine_failure_reviewer'],nplan['preserved_previous_nine_failure_report'],nplan['admission4_policy'],nplan['admission4_plan']]+nplan['prelaunch10_preserved']:assert sha(entry['path'])==entry['sha256']
endpointplan=L/'hol-native-promise-protocol-endpoint-plan-v1.json'
assert sha(endpointplan)=='23940dbf6fb9e217b0b55ba747571fd3bb45c6034a6660f77f82dc357d2c1bdf';ep=json.loads(endpointplan.read_text())
m15path=Path(ep['current15_manifest']['path']);assert sha(m15path)==ep['current15_manifest']['sha256']=='a33ba6c01b9f7eb906fa87d5bcf280b13eb01b727f147ef1a0f68cbd81d4dec9'
m15=json.loads(m15path.read_text());assert m15['native_parents'][:-1]==m14['native_parents']and len(m15['native_parents'])==15
successref=ep['proof_checkpoint'];assert sha(successref['path'])==successref['sha256'];success=json.loads(Path(successref['path']).read_text())
assert success['status']=='native_promise_protocol_proof_ready_pending_independent_review'and success['child_actual_exit_verified']and success['new_parent_retained']
assert m15['native_parents'][-1]['identity']==success['new_parent_identity']==ep['expected_new_parent']and m15['native_parents'][-1]['baseline_units']==433
forceplan=L/'hol-native-promise-force-endpoint-plan-v1.json';assert sha(forceplan)=='c4c0f5ae227fd7bf0b344a1d934a5a4e79672e57066160c03d470fa3dabd3229';forceep=json.loads(forceplan.read_text())
m16path=Path(forceep['current16_manifest']['path']);assert sha(m16path)==forceep['current16_manifest']['sha256']=='5d828baebe36144f4fcd203e853f1660f8655a843b568a27f9381199fa7ba809';m16=json.loads(m16path.read_text())
assert m16['native_parents'][:-1]==m15['native_parents']and len(m16['native_parents'])==16
forcecp=json.loads(Path(forceep['proof_checkpoint']['path']).read_text());assert sha(forceep['proof_checkpoint']['path'])==forceep['proof_checkpoint']['sha256']
assert m16['native_parents'][-1]['identity']==forcecp['new_parent_identity']and m16['native_parents'][-1]['baseline_units']==437
cacheplan=L/'hol-native-promise-force-cache-endpoint-plan-v1.json';assert sha(cacheplan)=='8e3bdf8265b69fa8547a90d967f0347b302b85b4c59476dd13bfa2346f9fd039';cacheep=json.loads(cacheplan.read_text())
m17path=Path(cacheep['current17_manifest']['path']);assert sha(m17path)==cacheep['current17_manifest']['sha256']=='dfca6bad06c048e9e0de9533adce268b88080d0523744e4690ef3c5061d1af9b';m17=json.loads(m17path.read_text())
assert m17['native_parents'][:-1]==m16['native_parents']and len(m17['native_parents'])==17
cachecp=json.loads(Path(cacheep['proof_checkpoint']['path']).read_text());assert sha(cacheep['proof_checkpoint']['path'])==cacheep['proof_checkpoint']['sha256']
assert m17['native_parents'][-1]['identity']==cachecp['new_parent_identity']and m17['native_parents'][-1]['baseline_units']==441
j=dict(j);j['native_parents']=m17['native_parents']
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
# Authenticate every accepted native birth-log prefix without replaying any HOL code.
assert len(nplan['accepted_birth_prefixes'])==14
for entry in nplan['accepted_birth_prefixes']:
 assert sha(entry['receipt']['path'])==entry['receipt']['sha256']
 cp=json.loads(Path(entry['receipt']['path']).read_text());pid=entry['pid']
 assert entry['identity']==next(e['identity']for e in j['native_parents']if e['identity']['pid']==pid)
 if pid==79117:
  assert cp['pid']==pid and cp['persistent_server_retained']and cp['startup_log_bytes']==entry['prefix_bytes']and cp['startup_log_sha256']==entry['prefix_sha256']
 else:
  assert cp['new_parent_identity']==entry['identity']and cp['child_actual_exit_verified']and cp['new_parent_retained']
  assert cp['new_session_log_bytes']==entry['prefix_bytes']and cp['new_session_log_sha256']==entry['prefix_sha256']
 contents=Path(entry['log']).read_bytes();assert len(contents)>=entry['prefix_bytes']
 assert hashlib.sha256(contents[:entry['prefix_bytes']]).hexdigest()==entry['prefix_sha256']
# The successful fresh-table request is the only append between3731 birth and failure1.
fp=nplan['accepted_fresh_table_child'];assert sha(fp['path'])==fp['sha256'];fresh=json.loads(Path(fp['path']).read_text())
assert fresh['child_actual_exit_verified']and fresh['new_parent_retained']and fresh['old_parent_identity']['pid']==3731
ft=Path(fresh['target_log']);assert sha(ft)==fresh['target_log_sha256'];ftext=ft.read_bytes()
birth=next(e for e in nplan['accepted_birth_prefixes']if e['pid']==3731)
OD=Path(selected['session_directory']);current=(OD/'session.log').read_bytes()
assert fresh['old_log_offset']==birth['prefix_bytes']and current[fresh['old_log_offset']:fresh['old_log_offset']+len(ftext)]==ftext
expected_offset=fresh['old_log_offset']+len(ftext);failures=[]
assert len(nplan['failure_chain'])==10 and [x['attempt']for x in nplan['failure_chain']]==[1,2,3,4,5,6,7,8,9,11]
assert nplan['admission4_policy']['sha256']=='9e3a2fede79d0afc534c7a702e6ed1934f2b09d00e66db95f98668924ed8cc68'
prelaunch=json.loads(Path(nplan['prelaunch10_preserved'][2]['path']).read_text())
assert prelaunch['executed_failed_requests']==9 and prelaunch['proof_request_not_created']and prelaunch['current_boundary_unchanged']
# The same previously unused nonce/request paths are consumed only by attempt11.
# Historical prelaunch absence is not asserted for the now-completed request.
assert not(L/'hol-native-promise-protocol-proof-attempt10-checkpoint.json').exists()
for failure in nplan['failure_chain']:
 for key in ['checkpoint','proposal','target_log','archive']:assert sha(failure[key]['path'])==failure[key]['sha256']
 cp=json.loads(Path(failure['checkpoint']['path']).read_text());pp=json.loads(Path(failure['proposal']['path']).read_text())
 assert cp['proposal_sha256']==failure['proposal']['sha256']
 expected_limits=dict(proof['limits'],prelaunch_free_kib=(4194304 if failure['attempt']==11 else 6291456))
 if failure['attempt']>=3:
  compact=pp;bp=compact['base_proposal'];assert sha(bp['path'])==bp['sha256']=='f97fa207e62d92ddc1c968195be3d83ebc824ffe902c23984d56ce516c953e96'
  pp=json.loads(Path(bp['path']).read_text());assert pp['limits']==proof['limits']and compact['limits']==expected_limits;pp['limits']=expected_limits
  assert set(compact['overrides'])=={'request_directory','new_session_directory','nonce','load_objects','request_sha256','request_bytes','queue_boundary_verifier','queue_boundary_verifier_sha256','retained_parents_verifier','retained_parents_verifier_sha256'}
  pp.update(compact['overrides'])
  for path,h in compact['additional_pins'].items():
   if path in pp['pinned_files']:assert pp['pinned_files'][path]==h
   pp['pinned_files'][path]=h
 for path,h in pp['pinned_files'].items():assert sha(path)==h,('changed failed-attempt input',path)
 assert cp['status']=='native_promise_protocol_proof_failed_or_guarded'and cp['guard_stop']is None and cp['discovery_errors']==[]
 if failure['attempt']in (3,4,7,11):
  assert cp['limits']==expected_limits and failure['expected_failure']in cp['exception']
  assert cp['cleanup']==[dict(identity=cp['child_identity'],signal='SIGTERM')]and cp['old_parent_never_signalled']
  assert cp['elapsed_seconds']>=180 and cp['peak_new_groups_rss_kib']<1048576 and cp['minimum_actual_free_kib']>=2097152 and cp['minimum_pressure_free_percent']>=20
  assert sha(failure['wrapper']['path'])==failure['wrapper']['sha256'];wr=json.loads(Path(failure['wrapper']['path']).read_text())
  assert wr['helper_exit_code']==1 and wr['helper_reaped']and wr['raw_checkpoint_sha256']==wr['durable_checkpoint_sha256']==failure['checkpoint']['sha256']
  assert sha(wr['raw_checkpoint'])==failure['checkpoint']['sha256']and sha(wr['stdoutstderr'])==wr['stdoutstderr_sha256']
  if failure['attempt']in (7,11):
   assert wr['status']=='single_recipe_helper_terminal'and wr['stage']=='proof'and wr['remaining_helper_group']==[]and wr['helper_group_readback_error']is None and not wr['stop_forwarded_to_exact_helper']and wr['exception']is None
   assert not wr['automatic_retry_performed']and not wr['acceptance_promotion_performed']
  else:assert wr['proof_remaining_authenticated_new_processes']==[]and not wr['proof_new_parent_retained']and not wr['proof_old_active_file_exists']
 else:
  assert cp['cleanup']==[]
  if failure['attempt']in (5,6,8,9):
   assert cp['limits']==expected_limits and cp['old_parent_never_signalled']
   assert cp['elapsed_seconds']<180 and cp['peak_new_groups_rss_kib']<1048576 and cp['minimum_actual_free_kib']>=2097152 and cp['minimum_pressure_free_percent']>=20
   assert sha(failure['wrapper']['path'])==failure['wrapper']['sha256'];wr=json.loads(Path(failure['wrapper']['path']).read_text())
   assert wr['helper_exit_code']==1 and wr['helper_reaped']and wr['raw_checkpoint_sha256']==wr['durable_checkpoint_sha256']==failure['checkpoint']['sha256']
   assert sha(wr['raw_checkpoint'])==failure['checkpoint']['sha256']and sha(wr['stdoutstderr'])==wr['stdoutstderr_sha256']
   if failure['attempt']in (8,9):
    assert wr['status']=='single_recipe_helper_terminal'and wr['stage']=='proof'and wr['remaining_helper_group']==[]and wr['helper_group_readback_error']is None and not wr['stop_forwarded_to_exact_helper']and wr['exception']is None
    assert not wr['automatic_retry_performed']and not wr['acceptance_promotion_performed']
   else:assert wr['proof_remaining_authenticated_new_processes']==[]and not wr['proof_new_parent_retained']and not wr['proof_old_active_file_exists']
 assert not cp['new_parent_retained']and cp['remaining_authenticated_new_processes']==[]and not cp['old_active_file_exists']
 assert cp['request_sent']and cp['child_acknowledged']and cp['child_identity']==cp['acknowledged_identity']
 assert cp['old_parent_identity']==pp['old_parent_identity']==selected['identity']
 assert cp['old_log_offset']==expected_offset
 state=cp['request_write_state'];assert state['offset']==cp['request_bytes']==pp['request_bytes']==(672 if failure['attempt']in (9,11)else 668) and not state['events']and cp['pipe_buf']==512
 position=0
 for call in state['calls']:
  assert call['offset']==position and 0<=call['count']<=call['requested']<=cp['pipe_buf'];position+=call['count']
 assert position==pp['request_bytes']
 Q=Path(pp['request_directory']);ND=Path(pp['new_session_directory'])
 assert (Q/'request.txt').read_bytes()==('\t'.join(pp['load_objects'])+'\n').encode()
 assert sha(Q/'request.txt')==pp['request_sha256']==cp['request_sha256']
 assert sha(cp['target_log'])==cp['target_log_sha256']==failure['target_log']['sha256']
 target=Path(cp['target_log']).read_bytes();text=target.decode();assert current[expected_offset:expected_offset+len(target)]==target
 expected_offset+=len(target)
 child=cp['child_identity'];admit='[NATIVE PROMISE PROTOCOL ADMITTED] '+str(child['pid'])+' '+pp['nonce']
 if failure['attempt']in (3,4,7,11):
  signal_line=failure['expected_signal_line'];assert text.count(admit)==text.count(signal_line)==text.count('[NATIVE STATIC FOURTH32 READY]')==1
  assert text.index(admit)<text.index(signal_line)<text.index('[NATIVE STATIC FOURTH32 READY]')and '[NATIVE STATIC FOURTH32 FAIL]'not in text
  assert '[NATIVE STATIC FOURTH32 CHILD EXIT]'not in text and text.endswith(signal_line+'\n[NATIVE STATIC FOURTH32 READY]\n')
 else:
  assert text.count(admit)==text.count('[NATIVE STATIC FOURTH32 FAIL]')==text.count('[NATIVE STATIC FOURTH32 CHILD EXIT] 1')==text.count('[NATIVE STATIC FOURTH32 READY]')==1
  assert text.index(admit)<text.index('[NATIVE STATIC FOURTH32 FAIL]')<text.index('[NATIVE STATIC FOURTH32 CHILD EXIT] 1')<text.index('[NATIVE STATIC FOURTH32 READY]')
  assert text.endswith('[NATIVE STATIC FOURTH32 READY]\n')and failure['expected_failure']in text and failure['expected_binding']in text
 for absent in ['[SOURCE ACTUAL PROMISE PROTOCOL VERIFIED]','[NATIVE PROMISE PROTOCOL EXPORT]','[NATIVE PROMISE PROTOCOL SERVER STARTED]']:assert absent not in text
 if failure['attempt']in (4,5,6):
  import re
  assert re.findall(r'^\[SOURCE PROMISE STAGE\] (\S+)$',text,re.M)==failure['expected_stage_labels']and failure['expected_stage_labels'][-1]=='SOURCE_PROMISE_TICK_GOOD'
 if failure['attempt']==7:
  import re
  assert re.findall(r'^\[SOURCE PROMISE STAGE\] (\S+)$',text,re.M)==failure['expected_stage_labels']and failure['expected_stage_labels'][-1]=='SOURCE_PROMISE_TICK_RETAINS'
 if failure['attempt']==8:
  import re
  assert re.findall(r'^\[SOURCE PROMISE STAGE\] (\S+)$',text,re.M)==failure['expected_stage_labels']and failure['expected_stage_labels'][-1]=='SOURCE_PROMISE_READ_RESOLVED'
 if failure['attempt']==9:
  import re
  assert re.findall(r'^\[SOURCE PROMISE STAGE\] (\S+)$',text,re.M)==failure['expected_stage_labels']and failure['expected_stage_labels'][-1]=='SOURCE_PROMISE_DRIVE_HISTORY'
 if failure['attempt']==11:
  import re
  assert re.findall(r'^\[SOURCE PROMISE STAGE\] (\S+)$',text,re.M)==failure['expected_stage_labels']and failure['expected_stage_labels'][-1]=='SOURCE_PROMISE_CALL_COMPLETE'and len(failure['expected_stage_labels'])==21
 if failure['attempt']==6:
  marker='[SOURCE PROMISE TICK_GOOD RESIDUAL]'
  assert text.count(marker)==1 and text[text.index(marker):text.index('[NATIVE STATIC FOURTH32 FAIL]')]==failure['expected_residual']
 assert ND.is_dir()and not list(ND.iterdir())and not(OD/'active.pid').exists()
 alive=[x for x in rows if x['pid']==child['pid']]
 if alive:assert subprocess.check_output(['/bin/ps','-p',str(child['pid']),'-o','lstart='],text=True,timeout=10).strip()!=child['start_lstart']
 assert not[x for x in rows if x['pgid']==child['pgid']]
 failures.append(dict(attempt=failure['attempt'],checkpoint_sha256=failure['checkpoint']['sha256'],child_identity=child,child_exit_code=(None if failure['attempt']in (3,4,7,11)else 1),child_signal_OCaml=(-11 if failure['attempt']in (3,4,7,11)else None),deadline_cleanup=(failure['attempt']in (3,4,7,11)),reaped_by_parent=True,authenticated_group_absent=True,request_bytes=pp['request_bytes'],complete_request=True,old_log_offset=cp['old_log_offset'],target_log_sha256=sha(cp['target_log']),new_session_empty=True,accepted_exports=0))
# Authenticate the single successful suffix after all ten preserved failures.
assert success['old_log_offset']==expected_offset and success['old_parent_identity']==selected['identity']
assert sha(success['target_log'])==success['target_log_sha256']
successbytes=Path(success['target_log']).read_bytes();assert current[expected_offset:]==successbytes
promise_idle=L/'hol-native-promise-force-cache-idle-v1.py';assert sha(promise_idle)=='b041730af3366cd719fe12c4e783b2dd7044df6bc5d912eaf62cf52aa10853dd'
pr=subprocess.run(['python3',str(promise_idle)],capture_output=True,text=True,timeout=120);assert pr.returncode==0,(pr.stdout,pr.stderr)
promise_idle_result=json.loads(pr.stdout);assert promise_idle_result['new_parent']==success['new_parent_identity']and promise_idle_result['no_active_child']
expected_offset+=len(successbytes);assert expected_offset==len(current),'unreviewed trailing parent log data' 
# Recheck the accepted table-model child and old20636 parent using its original
# artifact/ordered export/queue-boundary verifier, not a stale promise suffix check.
table=nplan['table_checkpoint'];idle=nplan['table_idle_reviewer']
assert sha(table['path'])==table['sha256']and sha(idle['path'])==idle['sha256']=='5f4c3fdc289fa7d8dee22a6f61db944ac74e238930f21255cd24b2eedce14941'
r=subprocess.run(['python3',idle['path'],'--checkpoint',table['path'],'--checkpoint-sha256',table['sha256']],capture_output=True,text=True,timeout=120)
assert r.returncode==0,(r.stdout,r.stderr);table_idle=json.loads(r.stdout)
assert table_idle['new_parent']==m14['native_parents'][-1]['identity']and table_idle['baseline_units']==438 and table_idle['no_active_child']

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
result=dict(status='exact17_native_48_terminal_cache3_and_all_prior_boundaries_passed',cache_success=promise_idle_result['cache_success'],cache_endpoint_plan_sha256=sha(cacheplan),current17_manifest_sha256=sha(m17path),force_success=promise_idle_result['force_success'],force_endpoint_plan_sha256=sha(forceplan),current16_manifest_sha256=sha(m16path),force_failure=promise_idle_result['force_failure'],force_executed_failure_count=4,force_deadline_failure_count=1,force_ordinary_failure_count=3,force_failure_chain=promise_idle_result['force_failure_chain'],plan_sha256=sha(newplan),original_preservation_plan_sha256=sha(P),reviewer_sha256=sha(__file__),historical_archive_sha256=sha(A),incident_sha256=sha(I),native_parents=native,native_count=17,native_second_identity_idle_scan_passed=True,linux_terminal_count=48,linux_live_count_claimed=0,linux_live_count_is_not_a_new_proc_scan=True,old61_manifest_unchanged=True,all3213_host_artifacts_rehashed=True,linux_historical_receipts_rehashed=len(receipts),selected_baseline3731_429_unchanged=True,accepted_native_birth_prefixes_checked=17,new_promise_birth_prefix_and_success_checked=promise_idle_result,current15_manifest_sha256=sha(m15path),endpoint_plan_sha256=sha(endpointplan),accepted_fresh_table_child_prefix_sha256=fresh['target_log_sha256'],accepted_table_model_idle=table_idle,complete_failed_request_chain=failures,current3731_log_sha256=hashlib.sha256(current).hexdigest(),no_unreviewed_trailing_log=True,compile_guards=controls['limits'],proof_guard_reference=proof['limits'],current_proof_guard_reference=dict(proof['limits'],prelaunch_free_kib=4194304),executed_failure_count=10,external_executed_attempts=[1,2,3,4,5,6,7,8,9,11],prelaunch_attempt10_preserved_separately=True,no_live_HOL_state_query_or_new_theorem_claim=True,no_compiler_proof_fifo_signal_daemon_container_or_parent_action=True,review_does_not_grant_compilation=True)
assert not out.exists();out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(status=result['status'],report=str(out),sha256=sha(out)),indent=2))
