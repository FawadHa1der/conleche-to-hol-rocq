"""Read-only exact promise21 endpoint/old-parent identity and queue boundary.
No compiler, HOL initializer, FIFO content access, signals or parent mutation.
"""
from pathlib import Path
import hashlib,json,re,stat,subprocess
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def loadref(e):
 assert sha(e['path'])==e['sha256'];return json.loads(Path(e['path']).read_text())
M=L/'hol-native-promise-protocol-endpoint-plan-v1.json';assert sha(M)=='23940dbf6fb9e217b0b55ba747571fd3bb45c6034a6660f77f82dc357d2c1bdf';m=json.loads(M.read_text())
c=loadref(m['proof_checkpoint']);q=loadref(m['proof_proposal']);p=loadref(q['base_proposal']);p.update(q['overrides']);p['limits']=q['limits']
assert c['proposal_sha256']==m['proof_proposal']['sha256']and c['status']=='native_promise_protocol_proof_ready_pending_independent_review'
assert c['new_parent_retained']and c['child_actual_exit_verified']and c['old_parent_never_signalled']
assert c['guard_stop']is None and c['exception']is None and c['cleanup']==[]and c['closed_exports']==21 and c['source_axioms']==3
assert c['limits']==dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=4194304)
pins=dict(p['pinned_files'])
for f,h in q['additional_pins'].items():
 if f in pins:assert pins[f]==h
 pins[f]=h
for f,h in pins.items():assert sha(f)==h,('changed pin',f)
N=Path(p['new_session_directory']);O=Path(p['old_session_directory']);new=c['new_parent_identity'];old=c['old_parent_identity'];child=c['child_identity']
assert new==m['expected_new_parent']and old==p['old_parent_identity']
assert sha(N/'baseline-units.txt')==c['baseline_sha256']and (N/'baseline-units.txt').read_text().splitlines()==c['new_baseline_units']==p['expected_baseline_units']and len(c['new_baseline_units'])==433
assert (N/'origin.txt').read_text().splitlines()==[str(child['pid']),str(new['pid']),str(new['pgid']),p['nonce']]
assert sha(c['target_log'])==c['target_log_sha256'];tail=Path(c['target_log']).read_text()
for marker in p['required_fresh_log_markers']:assert tail.count(marker)==1,marker
for bad in p['forbidden_markers']:assert bad not in tail,bad
names=[n.split('.',1)[1]for n in p['expected_exports']]
assert re.findall(r'^\[SOURCE PROMISE STAGE\] (\S+)$',tail,re.M)==names
assert re.findall(r'^\[SOURCE ACTUAL PROMISE PROTOCOL VERIFIED\] (\S+)$',tail,re.M)==names
markers=['[NATIVE PROMISE PROTOCOL ADMITTED] '+str(child['pid'])+' '+p['nonce'],
 '[NATIVE PROMISE PROTOCOL EXPORT AUDIT PASS] closed_exports=21 exactly_three_source_axioms=true',
 '[NATIVE PROMISE PROTOCOL SERVER STARTED] '+str(new['pid']),
 '[NATIVE STATIC FOURTH32 PASS]','[NATIVE STATIC FOURTH32 CHILD EXIT] 0','[NATIVE STATIC FOURTH32 READY]']
assert all(tail.count(x)==1 for x in markers)and [tail.index(x)for x in markers]==sorted(tail.index(x)for x in markers)
assert tail.endswith('[NATIVE STATIC FOURTH32 CHILD EXIT] 0\n[NATIVE STATIC FOURTH32 READY]\n')
assert sha(c['export_ledger'])==c['export_ledger_sha256'];ledger=json.loads(Path(c['export_ledger']).read_text())
exports=re.findall(r'^\[NATIVE PROMISE PROTOCOL EXPORT\] (\S+) ([0-9a-f]+)$',tail,re.M)
assert [n for n,v in exports]==[x['name']for x in ledger]==p['expected_exports']and len(exports)==21
for row,(name,hexvalue)in zip(ledger,exports):
 assert row['name']==name and row['hypotheses']==[]and row['encoding']=='native_export_term-v1'and row['conclusion_hex']==hexvalue
 assert hashlib.sha256(bytes.fromhex(hexvalue)).hexdigest()==row['conclusion_sha256']
positions=[tail.index('[NATIVE PROMISE PROTOCOL EXPORT] '+n+' ')for n in p['expected_exports']]
assert positions==sorted(positions)and positions[-1]<tail.index(markers[1])
# Preserve the accepted birth bytes and authenticate the one completed failed append.
def regular_bytes(path):
 path=Path(path);assert stat.S_ISREG(path.lstat().st_mode),path;return path.read_bytes()
Chain=L/'hol-native-parent-preservation-after-force-failure4-plan-v1.json';assert sha(Chain)=='6cd8e0ecc596e22f72687a2412564738e0b41d1cfff1894eea2db3d76cd01a71';chain=json.loads(regular_bytes(Chain))
assert len(chain['failure_plans'])==chain['force_failure_count']==4
for entry in chain['prior_boundary_evidence']:assert hashlib.sha256(regular_bytes(entry['path'])).hexdigest()==entry['sha256']
log=regular_bytes(c['new_session_log']);birth=log[:c['new_session_log_bytes']]
assert hashlib.sha256(birth).hexdigest()==c['new_session_log_sha256']
assert birth.decode()=='[NATIVE PROMISE PROTOCOL BASELINE] units=433 nonce='+p['nonce']+'\n[NATIVE PROMISE PROTOCOL READY]\n'
expected_force_offset=len(birth);assert expected_force_offset==132
force_failures=[]
for fref in chain['failure_plans']:
 F=Path(fref['path']);assert hashlib.sha256(regular_bytes(F)).hexdigest()==fref['sha256'];f=json.loads(regular_bytes(F))
 for entry in f['evidence']+[f['prior15_manifest'],f['prior15_reviewer'],f['prior_protocol_idle'],f['accepted_protocol_endpoint'],f['failed_proposal']]:
  assert hashlib.sha256(regular_bytes(entry['path'])).hexdigest()==entry['sha256']
 fc=loadref(f['checkpoint']);fw=loadref(f['wrapper']);fq=loadref(f['failed_proposal']);fp=loadref(fq['base_proposal']);fp.update(fq['overrides']);fp['limits']=fq['limits']
 assert sha(fq['runner'])==fq['runner_sha256']
 failedpins=dict(fp['pinned_files'])
 for path,h in fq['additional_pins'].items():
  if path in failedpins:assert failedpins[path]==h
  failedpins[path]=h
 for path,h in failedpins.items():assert sha(path)==h,('changed failed force input',path)
 assert fc['proposal_sha256']==f['failed_proposal']['sha256']and fc['old_parent_identity']==new==f['old_parent']==fp['old_parent_identity']
 assert fc['status']=='native_promise_force_proof_failed_or_guarded'and fc['guard_stop']is None and fc['discovery_errors']==[]
 deadline=f.get('deadline_failure',False)
 if deadline:
  assert f['force_executed_failed_requests']==3 and f['expected_failure']=='native warm180second deadline'and f['expected_failure']in fc['exception']
  assert fc['cleanup']==[dict(identity=fc['child_identity'],signal='SIGTERM')]and fc['elapsed_seconds']>=180
 else:assert fc['cleanup']==[]and 0<fc['elapsed_seconds']<180
 assert fc['old_parent_never_signalled']and not fc['new_parent_retained']and not fc['old_active_file_exists']and fc['remaining_authenticated_new_processes']==[]
 assert fc['request_sent']and fc['child_acknowledged']and fc['child_identity']==fc['acknowledged_identity']==f['failed_child']
 assert fc['new_groups']=={str(fc['child_identity']['pgid']):fc['child_identity']}
 assert fc['limits']==fp['limits']==f['limits']==dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=4194304)
 assert fc['peak_new_groups_rss_kib']<1048576 and fc['minimum_actual_free_kib']>=2097152 and fc['minimum_pressure_free_percent']>=20
 assert fw['status']=='single_recipe_helper_terminal'and fw['stage']=='proof'and fw['helper_exit_code']==1 and fw['helper_reaped']and fw['remaining_helper_group']==[]
 assert fw['helper_group_readback_error']is None and fw['exception']is None and not fw['stop_forwarded_to_exact_helper']and not fw['automatic_retry_performed']and not fw['acceptance_promotion_performed']
 assert fw['raw_checkpoint_sha256']==fw['durable_checkpoint_sha256']==f['checkpoint']['sha256']
 assert hashlib.sha256(regular_bytes(fw['raw_checkpoint'])).hexdigest()==f['checkpoint']['sha256']
 assert hashlib.sha256(regular_bytes(fw['stdoutstderr'])).hexdigest()==fw['stdoutstderr_sha256']
 for entry in fw['archived_raw_files']:
  assert regular_bytes(entry['original'])==regular_bytes(entry['path'])and sha(entry['path'])==entry['sha256']
 state=fc['request_write_state'];assert state['offset']==fc['request_bytes']==fp['request_bytes']==644 and not state['events']and fc['pipe_buf']==512
 position=0
 for call in state['calls']:
  assert call['offset']==position and 0<call['count']<=call['requested']<=fc['pipe_buf'];position+=call['count']
 assert position==644
 Q=Path(fp['request_directory']);D=Path(fp['new_session_directory'])
 request=regular_bytes(Q/'request.txt');assert request==('\t'.join(fp['load_objects'])+'\n').encode()
 assert hashlib.sha256(request).hexdigest()==fc['request_sha256']==fp['request_sha256']
 ftarget=regular_bytes(fc['target_log']);assert hashlib.sha256(ftarget).hexdigest()==fc['target_log_sha256']==f['target_log']['sha256']
 assert ftarget==regular_bytes(f['target_log']['path']);ftext=ftarget.decode()
 admitted='[NATIVE PROMISE FORCE ADMITTED] '+str(fc['child_identity']['pid'])+' '+fp['nonce']
 if deadline:
  markers=[admitted,f['expected_signal_line'],'[NATIVE PROMISE PROTOCOL READY]']
  assert f['expected_signal_line']=='[NATIVE PROMISE PROTOCOL CHILD SIGNAL] -11'
  assert '[NATIVE PROMISE PROTOCOL FAIL]'not in ftext and '[NATIVE PROMISE PROTOCOL CHILD EXIT]'not in ftext
 else:
  markers=[admitted,'[NATIVE PROMISE PROTOCOL FAIL]','[NATIVE PROMISE PROTOCOL CHILD EXIT] 1','[NATIVE PROMISE PROTOCOL READY]']
  assert f['expected_failure']in ftext and f['expected_binding']in ftext
 assert all(ftext.count(v)==1 for v in markers)and [ftext.index(v)for v in markers]==sorted(ftext.index(v)for v in markers)
 assert ftext.endswith(markers[-2]+'\n'+markers[-1]+'\n')
 assert re.findall(r'^\[SOURCE FORCE STAGE\] (\S+)$',ftext,re.M)==f['expected_stage_labels']
 for absent in ['[SOURCE ACTUAL PROMISE FORCE VERIFIED]','[NATIVE PROMISE FORCE EXPORT]','[NATIVE PROMISE FORCE EXPORT AUDIT PASS]','[NATIVE PROMISE FORCE SERVER STARTED]','[NATIVE PROMISE PROTOCOL PASS]']:
  assert absent not in ftext
 assert D.is_dir()and not list(D.iterdir())and not(N/'active.pid').exists()
 result=loadref(f['recipe_result']);assert result['status']=='recipe_stopped_no_retry'and not result['automatic_retry_performed']and not result['acceptance_promotion_performed']
 if 'expected_residual'in f:
  marker='[SOURCE FORCE STEP_GOOD RESIDUAL]';assert ftext.count(marker)==f['residual_count']==2
  assert ftext[ftext.index(marker):ftext.index('[NATIVE PROMISE PROTOCOL FAIL]')]==f['expected_residual']
 assert fc['old_log_offset']==expected_force_offset and log[expected_force_offset:expected_force_offset+len(ftarget)]==ftarget
 expected_force_offset+=len(ftarget)
 force_failures.append(dict(plan_sha256=sha(F),checkpoint_sha256=f['checkpoint']['sha256'],wrapper_sha256=f['wrapper']['sha256'],failed_child=fc['child_identity'],helper_pid=fw['helper_pid'],child_exit_code=(None if deadline else 1),child_signal_OCaml=(-11 if deadline else None),deadline_cleanup=deadline,child_reaped_by_parent=True,helper_exit_code=1,helper_reaped=True,request_complete=True,request_bytes=644,old_log_offset=fc['old_log_offset'],target_log_sha256=fc['target_log_sha256'],new_parent_accepted=False,accepted_force_exports=0))
# Authenticate the sole successful force append after all four preserved failures.
FM=L/'hol-native-promise-force-endpoint-plan-v1.json';assert sha(FM)=='c4c0f5ae227fd7bf0b344a1d934a5a4e79672e57066160c03d470fa3dabd3229';fm=json.loads(regular_bytes(FM))
fcp=loadref(fm['proof_checkpoint']);fq=loadref(fm['proof_proposal']);fp=loadref(fq['base_proposal']);fp.update(fq['overrides']);fp['limits']=fq['limits']
assert fcp['status']=='native_promise_force_proof_ready_pending_independent_review'and fcp['new_parent_retained']and fcp['child_actual_exit_verified']and fcp['old_parent_never_signalled']
assert fcp['proposal_sha256']==fm['proof_proposal']['sha256']and fcp['old_parent_identity']==new and fcp['new_parent_identity']==fm['expected_new_parent']
assert fcp['guard_stop']is None and fcp['exception']is None and fcp['cleanup']==[]and fcp['closed_exports']==11 and fcp['source_axioms']==3
assert fcp['limits']==fp['limits']==dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=4194304)
assert fcp['old_log_offset']==expected_force_offset
ftarget=regular_bytes(fcp['target_log']);assert sha(fcp['target_log'])==fcp['target_log_sha256']and log[expected_force_offset:]==ftarget
expected_force_offset+=len(ftarget);assert expected_force_offset==len(log),'unreviewed trailing force parent log data'
ftext=ftarget.decode();fchild=fcp['child_identity'];fnew=fcp['new_parent_identity'];FN=Path(fp['new_session_directory'])
assert fcp['acknowledged_identity']==fchild
assert fcp['new_baseline_units']==fp['expected_baseline_units']and len(fcp['new_baseline_units'])==437
assert sha(FN/'baseline-units.txt')==fcp['baseline_sha256']and(FN/'baseline-units.txt').read_text().splitlines()==fcp['new_baseline_units']
assert (FN/'origin.txt').read_text().splitlines()==[str(fchild['pid']),str(fnew['pid']),str(fnew['pgid']),fp['nonce']]
flog_all=regular_bytes(fcp['new_session_log']);flog=flog_all[:fcp['new_session_log_bytes']];assert len(flog)==fcp['new_session_log_bytes']==126 and hashlib.sha256(flog).hexdigest()==fcp['new_session_log_sha256']
assert flog.decode()=='[NATIVE PROMISE FORCE BASELINE] units=437 nonce='+fp['nonce']+'\n[NATIVE PROMISE FORCE READY]\n'
fnames=[x.split('.',1)[1]for x in fp['expected_exports']]
assert len(fnames)==11 and re.findall(r'^\[SOURCE FORCE STAGE\] (\S+)$',ftext,re.M)==fnames
assert re.findall(r'^\[SOURCE ACTUAL PROMISE FORCE VERIFIED\] (\S+)$',ftext,re.M)==fnames
for marker in fp['required_fresh_log_markers']:assert ftext.count(marker)==1,marker
for bad in fp['forbidden_markers']:assert bad not in ftext,bad
fmks=['[NATIVE PROMISE FORCE ADMITTED] '+str(fchild['pid'])+' '+fp['nonce'],'[NATIVE PROMISE FORCE EXPORT AUDIT PASS] closed_exports=11 exactly_three_source_axioms=true','[NATIVE PROMISE FORCE SERVER STARTED] '+str(fnew['pid']),'[NATIVE PROMISE PROTOCOL PASS]','[NATIVE PROMISE PROTOCOL CHILD EXIT] 0','[NATIVE PROMISE PROTOCOL READY]']
assert all(ftext.count(x)==1 for x in fmks)and [ftext.index(x)for x in fmks]==sorted(ftext.index(x)for x in fmks)
assert ftext.endswith('[NATIVE PROMISE PROTOCOL CHILD EXIT] 0\n[NATIVE PROMISE PROTOCOL READY]\n')
assert sha(fcp['export_ledger'])==fcp['export_ledger_sha256'];fledger=json.loads(regular_bytes(fcp['export_ledger']))
fexports=re.findall(r'^\[NATIVE PROMISE FORCE EXPORT\] (\S+) ([0-9a-f]+)$',ftext,re.M)
assert len(fexports)==11 and [x[0]for x in fexports]==[x['name']for x in fledger]==fp['expected_exports']
for item,(name,value)in zip(fledger,fexports):
 assert item['name']==name and item['hypotheses']==[]and item['encoding']=='native_export_term-v1'and item['conclusion_hex']==value
 assert hashlib.sha256(bytes.fromhex(value)).hexdigest()==item['conclusion_sha256']
assert ftext.index('[NATIVE PROMISE FORCE EXPORT] '+fp['expected_exports'][-1]+' ')<ftext.index(fmks[1])
force_success=dict(checkpoint_sha256=fm['proof_checkpoint']['sha256'],new_parent=fnew,old_parent=new,child_identity=fchild,baseline_units=437,closed_exports=11,source_axioms=3,no_active_child=True,complete_success_suffix_sha256=fcp['target_log_sha256'],ledger_sha256=fcp['export_ledger_sha256'])

# Authenticate the sole successful cache append after the accepted force birth.
CM=L/'hol-native-promise-force-cache-endpoint-plan-v1.json';assert sha(CM)=='8e3bdf8265b69fa8547a90d967f0347b302b85b4c59476dd13bfa2346f9fd039';cm=json.loads(regular_bytes(CM))
ccp=loadref(cm['proof_checkpoint']);cq=loadref(cm['proof_proposal']);cpp=loadref(cq['base_proposal']);cpp.update(cq['overrides']);cpp['limits']=cq['limits']
cpins=dict(cpp['pinned_files'])
for path,h in cq['additional_pins'].items():
 if path in cpins:assert cpins[path]==h
 cpins[path]=h
for path,h in cpins.items():assert sha(path)==h,('changed cache input',path)
assert sha(cq['runner'])==cq['runner_sha256']
assert ccp['status']=='native_promise_force_cache_proof_ready_pending_independent_review'and ccp['new_parent_retained']and ccp['child_actual_exit_verified']and ccp['old_parent_never_signalled']
assert ccp['proposal_sha256']==cm['proof_proposal']['sha256']and ccp['old_parent_identity']==fnew==cpp['old_parent_identity']and ccp['new_parent_identity']==cm['expected_new_parent']
assert ccp['guard_stop']is None and ccp['exception']is None and ccp['cleanup']==[]and ccp['closed_exports']==3 and ccp['source_axioms']==3
assert ccp['limits']==cpp['limits']==dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=4194304)
assert ccp['old_log_offset']==len(flog)==126
ctarget=regular_bytes(ccp['target_log']);assert sha(ccp['target_log'])==ccp['target_log_sha256']and flog_all[126:]==ctarget
ctext=ctarget.decode();cchild=ccp['child_identity'];cnew=ccp['new_parent_identity'];CN=Path(cpp['new_session_directory'])
assert ccp['acknowledged_identity']==cchild and ccp['new_groups']=={str(cchild['pgid']):cchild,str(cnew['pgid']):cnew}
assert ccp['new_baseline_units']==cpp['expected_baseline_units']and len(ccp['new_baseline_units'])==441
assert sha(CN/'baseline-units.txt')==ccp['baseline_sha256']and(CN/'baseline-units.txt').read_text().splitlines()==ccp['new_baseline_units']
assert (CN/'origin.txt').read_text().splitlines()==[str(cchild['pid']),str(cnew['pid']),str(cnew['pgid']),cpp['nonce']]
clog=regular_bytes(ccp['new_session_log']);assert len(clog)==ccp['new_session_log_bytes']==138 and hashlib.sha256(clog).hexdigest()==ccp['new_session_log_sha256']
assert clog.decode()=='[NATIVE PROMISE FORCE CACHE BASELINE] units=441 nonce='+cpp['nonce']+'\n[NATIVE PROMISE FORCE CACHE READY]\n'
cnames=[x.split('.',1)[1]for x in cpp['expected_exports']]
assert len(cnames)==3 and re.findall(r'^\[SOURCE ACTUAL FORCE CACHE VERIFIED\] (\S+)$',ctext,re.M)==cnames
for marker in cpp['required_fresh_log_markers']:assert ctext.count(marker)==1,marker
for bad in cpp['forbidden_markers']:assert bad not in ctext,bad
cmks=['[NATIVE PROMISE FORCE CACHE ADMITTED] '+str(cchild['pid'])+' '+cpp['nonce'],'[NATIVE PROMISE FORCE CACHE EXPORT AUDIT PASS] closed_exports=3 exactly_three_source_axioms=true','[NATIVE PROMISE FORCE CACHE SERVER STARTED] '+str(cnew['pid']),'[NATIVE PROMISE FORCE PASS]','[NATIVE PROMISE FORCE CHILD EXIT] 0','[NATIVE PROMISE FORCE READY]']
assert all(ctext.count(x)==1 for x in cmks)and [ctext.index(x)for x in cmks]==sorted(ctext.index(x)for x in cmks)
assert ctext.endswith('[NATIVE PROMISE FORCE CHILD EXIT] 0\n[NATIVE PROMISE FORCE READY]\n')
assert sha(ccp['export_ledger'])==ccp['export_ledger_sha256'];cledger=json.loads(regular_bytes(ccp['export_ledger']))
cexports=re.findall(r'^\[NATIVE PROMISE FORCE CACHE EXPORT\] (\S+) ([0-9a-f]+)$',ctext,re.M)
assert len(cexports)==3 and [x[0]for x in cexports]==[x['name']for x in cledger]==cpp['expected_exports']
for item,(name,value)in zip(cledger,cexports):
 assert item['name']==name and item['hypotheses']==[]and item['encoding']=='native_export_term-v1'and item['conclusion_hex']==value
 assert hashlib.sha256(bytes.fromhex(value)).hexdigest()==item['conclusion_sha256']
positions=[ctext.index('[NATIVE PROMISE FORCE CACHE EXPORT] '+name+' ')for name in cpp['expected_exports']]
assert positions==sorted(positions)and positions[-1]<ctext.index(cmks[1])
cache_success=dict(checkpoint_sha256=cm['proof_checkpoint']['sha256'],new_parent=cnew,old_parent=fnew,child_identity=cchild,baseline_units=441,closed_exports=3,source_axioms=3,no_active_child=True,complete_success_suffix_sha256=ccp['target_log_sha256'],ledger_sha256=ccp['export_ledger_sha256'])

force_failure=force_failures[-1]
oldlog=(O/'session.log').read_bytes();assert oldlog[c['old_log_offset']:]==tail.encode()
raw=subprocess.check_output(['/bin/ps','-axo','pid=,ppid=,pgid=,rss=,state=,comm='],text=True,timeout=10)
rows=[dict(pid=int(s[0]),ppid=int(s[1]),pgid=int(s[2]),rss_kib=int(s[3]),state=s[4],command=s[5])for line in raw.splitlines()if len(s:=line.split(None,5))==6]
for ident,D in [(old,O),(new,N),(fnew,FN),(cnew,CN)]:
 pid=ident['pid'];assert (D/'server.pid').read_text()==str(pid)+'\n'and not(D/'active.pid').exists()and stat.S_ISFIFO((D/'queue').stat().st_mode)
 group=[x for x in rows if x['pgid']==ident['pgid']];assert len(group)==1 and group[0]['pid']==pid and group[0]['state'].startswith('S'),group
 assert not any(x['ppid']==pid for x in rows)
 actual=dict(pid=pid,pgid=ident['pgid'],start_lstart=subprocess.check_output(['/bin/ps','-p',str(pid),'-o','lstart='],text=True,timeout=10).strip(),command=subprocess.check_output(['/bin/ps','-p',str(pid),'-o','command='],text=True,timeout=10).strip())
 assert actual==ident
assert not[x for x in rows if x['pgid']==child['pgid']]
if any(x['pid']==child['pid']for x in rows):assert subprocess.check_output(['/bin/ps','-p',str(child['pid']),'-o','lstart='],text=True,timeout=10).strip()!=child['start_lstart']
for failure in force_failures:
 ident=failure['failed_child']
 assert not[x for x in rows if x['pgid']==ident['pgid']]
 if any(x['pid']==ident['pid']for x in rows):assert subprocess.check_output(['/bin/ps','-p',str(ident['pid']),'-o','lstart='],text=True,timeout=10).strip()!=ident['start_lstart']
 assert not[x for x in rows if x['pid']==failure['helper_pid']or x['pgid']==failure['helper_pid']]
assert not[x for x in rows if x['pgid']==fchild['pgid']]
if any(x['pid']==fchild['pid']for x in rows):assert subprocess.check_output(['/bin/ps','-p',str(fchild['pid']),'-o','lstart='],text=True,timeout=10).strip()!=fchild['start_lstart']
assert not[x for x in rows if x['pgid']==cchild['pgid']]
if any(x['pid']==cchild['pid']for x in rows):assert subprocess.check_output(['/bin/ps','-p',str(cchild['pid']),'-o','lstart='],text=True,timeout=10).strip()!=cchild['start_lstart']
print(json.dumps(dict(status='native_promise_force_cache3_exact_parents_idle_verified',cache_success=cache_success,current71438_log_sha256=hashlib.sha256(flog_all).hexdigest(),force_success=force_success,force_failure=force_failure,force_failure_chain=force_failures,current36025_log_sha256=hashlib.sha256(log).hexdigest(),plan_sha256=sha(M),checkpoint_sha256=m['proof_checkpoint']['sha256'],new_parent=new,old_parent=old,baseline_units=433,closed_exports=21,source_axioms=3,no_active_child=True,complete_success_suffix_sha256=c['target_log_sha256'],no_unreviewed_trailing_log=True,read_only=True),sort_keys=True))
