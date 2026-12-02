"""Review-gated first three table-model theorem executions. Never signals the retained parent.
The request child must publish its identity and block until host acknowledgment.
Both target child PGID and any newly forked warm-parent PGID are monitored;
failed attempts terminate only authenticated newly created processes.
"""
from pathlib import Path
import argparse,hashlib,json,os,re,signal,stat,subprocess,time,traceback,tempfile
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for chunk in iter(lambda:f.read(1048576),b''):h.update(chunk)
 return h.hexdigest()
ap=argparse.ArgumentParser();ap.add_argument('--proposal-sha256',required=True);ap.add_argument('--run-reviewed',action='store_true');a=ap.parse_args()
P=L/'hol-native-table-model-proof-proposal-v3.json';assert sha(P)==a.proposal_sha256;d=json.loads(P.read_text());assert sha(__file__)==d['runner_sha256']
assert d['limits']==dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
for p,h in d['pinned_files'].items():assert sha(p)==h,('changed pin',p)

def write_complete(fd,payload,pipe_buf,state,check):
 assert isinstance(payload,bytes)and pipe_buf>0
 assert state['offset']==0 and state['calls']==[] and state['events']==[]
 while state['offset']<len(payload):
  check()
  chunk=payload[state['offset']:state['offset']+pipe_buf]
  # Defer only our timeout/termination handlers across the nonblocking syscall
  # plus accounting. An already completed write is recorded before a pending
  # handler can raise; all blocking waits and external checks remain unmasked.
  mask=signal.pthread_sigmask(signal.SIG_BLOCK,{signal.SIGALRM,signal.SIGTERM})
  retry=False
  try:
   try:n=os.write(fd,chunk)
   except InterruptedError:state['events'].append(dict(offset=state['offset'],event='EINTR'));retry=True
   except BlockingIOError:state['events'].append(dict(offset=state['offset'],event='EAGAIN'));retry=True
   else:
    assert 0<=n<=len(chunk),('invalid write count',n,len(chunk))
    state['calls'].append(dict(offset=state['offset'],requested=len(chunk),count=n))
    state['offset']+=n
    retry=n==0
  finally:signal.pthread_sigmask(signal.SIG_SETMASK,mask)
  if retry:time.sleep(.05)
 assert state['offset']==len(payload)

def host():
 v=subprocess.check_output(['/usr/bin/vm_stat'],text=True,timeout=10);page=int(re.search(r'page size of (\d+) bytes',v).group(1));count=int(re.search(r'^Pages free:\s+(\d+)\.',v,re.M).group(1))
 q=subprocess.check_output(['/usr/bin/memory_pressure','-Q'],text=True,timeout=10)
 return dict(actual_free_kib=count*page//1024,pressure_free_percent=int(re.search(r'free percentage: (\d+)%',q).group(1)))

def rows():
 raw=subprocess.check_output(['/bin/ps','-axo','pid=,ppid=,pgid=,rss=,state=,comm='],text=True,timeout=10)
 return [dict(pid=int(s[0]),ppid=int(s[1]),pgid=int(s[2]),rss_kib=int(s[3]),state=s[4],command=s[5])for line in raw.splitlines()if len(s:=line.split(None,5))==6]

def identity(pid):
 r=[x for x in rows()if x['pid']==pid];assert len(r)==1
 born=subprocess.check_output(['/bin/ps','-p',str(pid),'-o','lstart='],text=True,timeout=10).strip()
 cmd=subprocess.check_output(['/bin/ps','-p',str(pid),'-o','command='],text=True,timeout=10).strip()
 assert born and cmd
 return dict(pid=pid,pgid=r[0]['pgid'],start_lstart=born,command=cmd)

def complete_lines(path,count):
 if not path.exists():return None
 text=path.read_text()
 if not text.endswith('\n'):return None
 lines=text.splitlines()
 if len(lines)<count:return None
 assert len(lines)==count,('malformed control file',str(path))
 return lines

def present(ident):
 r=[x for x in rows()if x['pid']==ident['pid']]
 if not r:
  # A second fresh absence check rejects a PID that reappears/reuses the slot.
  assert not any(x['pid']==ident['pid']for x in rows()),('PID reappeared',ident)
  return False
 try:current=identity(ident['pid'])
 except (AssertionError,subprocess.CalledProcessError):
  # A normally exiting child may disappear between the first process list and
  # the identity samples. Only two fresh absence checks permit this outcome.
  # Any still-present PID, monitor failure, or observed identity mismatch fails.
  if any(x['pid']==ident['pid']for x in rows()):raise
  assert not any(x['pid']==ident['pid']for x in rows()),('PID reappeared',ident)
  return False
 assert current==ident,('PID identity changed',ident,current)
 return True

old=d['old_parent_identity'];opid=old['pid'];OD=Path(d['old_session_directory']);ND=Path(d['new_session_directory']);Q=Path(d['request_directory'])
assert identity(opid)==old
subprocess.run([d['python'],d['old_idle_verifier'],'--checkpoint',d['old_checkpoint'],'--checkpoint-sha256',d['old_checkpoint_sha256']],check=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=30)
subprocess.run([d['python'],d['queue_boundary_verifier']],check=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=30)
# Explicit approved13-native/48-terminal preservation gate, after all artifact/endpoint reads.
# No old61-live observation is substituted for this current readback.
preservation=d['current_preservation']
preservation_dir=Path(tempfile.mkdtemp(prefix='conleche-table-model-proof-preservation-'))
preservation_output=preservation_dir/'readback.json'
preservation_run=subprocess.run([d['python'],preservation['reviewer'],'--output',str(preservation_output)],
    stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=240)
(preservation_dir/'stdoutstderr.log').write_text(preservation_run.stdout)
print('PRESERVATION READBACK '+json.dumps(dict(exit_code=preservation_run.returncode,
    report=str(preservation_output),log=str(preservation_dir/'stdoutstderr.log'))),flush=True)
assert preservation_run.returncode==0,preservation_run.stdout
assert sha(preservation_output)==preservation['expected_report_sha256']
preservation_readback=json.loads(preservation_output.read_text())
assert preservation_readback['native_count']==13 and preservation_readback['linux_terminal_count']==48
assert preservation_readback['linux_live_count_claimed']==0
assert any(x['identity']==old and x['baseline_units']==434 for x in preservation_readback['native_parents'])
# Additive current boundary: the separately reviewed failed promise request on3731.
# Original13 preservation alone does not authenticate this appended chronological suffix.
failed_boundary=d['failure_suffix_revision']
failed_boundary_output=preservation_dir/'failed-promise-boundary.json'
failed_boundary_run=subprocess.run([d['python'],failed_boundary['reviewer'],'--output',str(failed_boundary_output)],
    stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=240)
(preservation_dir/'failed-promise-stdoutstderr.log').write_text(failed_boundary_run.stdout)
print('FAILED REQUEST BOUNDARY '+json.dumps(dict(exit_code=failed_boundary_run.returncode,
    report=str(failed_boundary_output))),flush=True)
assert failed_boundary_run.returncode==0,failed_boundary_run.stdout
assert sha(failed_boundary_output)==failed_boundary['expected_report_sha256']
failed_boundary_readback=json.loads(failed_boundary_output.read_text())
assert failed_boundary_readback['native_count']==13 and failed_boundary_readback['linux_terminal_count']==48
assert failed_boundary_readback['old_parent_ready'] and failed_boundary_readback['authenticated_child_group_absent']
assert failed_boundary_readback['child_actual_exit_code']==1 and not failed_boundary_readback['new_parent_created']
assert failed_boundary_readback['no_partial_queue_frame'] and failed_boundary_readback['accepted_exports']==0
initial=host();assert initial['actual_free_kib']>=6291456 and initial['pressure_free_percent']>=20,initial
assert any(x['pgid']==os.getpgrp()for x in rows()),'monitor invisible'
if not a.run_reviewed:
 print(json.dumps(dict(status='native_warm_inputs_parent_monitors_verified_no_request',host=initial)));raise SystemExit(0)
assert not Q.exists()and not ND.exists();Q.mkdir(parents=True);ND.mkdir();os.mkfifo(Q/'ack',0o600)
oldlog=OD/'session.log';offset=oldlog.stat().st_size
request='\t'.join(d['load_objects'])+'\n';assert hashlib.sha256(request.encode()).hexdigest()==d['request_sha256']
(Q/'request.txt').write_text(request)
report=dict(status='not_passed',proposal_sha256=a.proposal_sha256,old_parent_identity=old,old_log_offset=offset,request_sha256=d['request_sha256'],
 limits=d['limits'],old_parent_never_signalled=True,linux_parents_untouched=True,initial_host_sample=initial,
 preservation_readback=str(preservation_output),preservation_readback_sha256=sha(preservation_output),
 native_retained_before_request=13,linux_terminal_historical=48,linux_liveness_or_restoration_claim=False,
 failed_promise_boundary_readback=str(failed_boundary_output),failed_promise_boundary_sha256=sha(failed_boundary_output))
write_state=dict(offset=0,calls=[],events=[]);pipe_buf=os.pathconf(OD/'queue','PC_PIPE_BUF');assert pipe_buf>0
child=None;newparent=None;observed={};cleanup=[];discovery_errors=[];samples=[];stop=None;error=None;keep=False;acked=False;sent=False;peak=0;minfree=initial['actual_free_kib'];minpct=initial['pressure_free_percent'];start=time.monotonic()

def interrupted(signum,frame):raise RuntimeError('warm interrupted '+str(signum))
def expired(signum,frame):raise TimeoutError('native warm180second deadline')
signal.signal(signal.SIGTERM,interrupted);signal.signal(signal.SIGALRM,expired);signal.setitimer(signal.ITIMER_REAL,180)

def record_new(pid,expected_ppid=None):
 assert pid!=opid and pid!=os.getpid()
 ident=identity(pid);r=[x for x in rows()if x['pid']==pid][0]
 assert ident['command']==old['command']
 if expected_ppid is not None:assert r['ppid']==expected_ppid,(pid,r,expected_ppid)
 assert ident['pgid']==pid,(pid,ident)
 observed[pid]=ident;return ident

def discover_for_cleanup():
 global child,newparent
 # Recover exact identities if an exception/floor-stop occurred before normal
 # admission discovery. The source nonce binds this one request, not an old PID.
 marker=complete_lines(Q/'child-identity.txt',4);active=complete_lines(OD/'active.pid',1)
 if child is None and marker is not None and active is not None:
  if len(marker)==4:
   pid=int(marker[0])
   assert marker==[str(pid),str(opid),'expected_pgid='+str(pid),d['nonce']]
   assert (OD/'active.pid').read_text()==str(pid)+'\n'
   child=record_new(pid,opid);report['child_identity']=child
 if child is not None and newparent is None:
  tail=oldlog.read_bytes()[offset:].decode()
  started=re.findall(r'^\[NATIVE TABLE MODEL SERVER STARTED\] (\d+)\n',tail,re.M)
  assert len(started)<=1
  pid=None
  newpidlines=complete_lines(ND/'server.pid',1)
  if newpidlines is not None:pid=int(newpidlines[0])
  elif started:pid=int(started[0])
  if pid is not None and any(r['pid']==pid for r in rows()):
   if started:assert int(started[0])==pid
   newparent=record_new(pid);report['new_parent_identity']=newparent

def frame_check():
 global minfree,minpct,stop
 assert time.monotonic()-start<180,'request framing deadline'
 assert identity(opid)==old and not(OD/'active.pid').exists()
 h=host();minfree=min(minfree,h['actual_free_kib']);minpct=min(minpct,h['pressure_free_percent'])
 sample=dict(seconds=round(time.monotonic()-start,3),phase='framing',request_bytes_written=write_state['offset'],new_groups_rss_kib=0,host=h,processes=[]);samples.append(sample)
 if h['actual_free_kib']<2097152 or h['pressure_free_percent']<20:
  stop=sample;raise RuntimeError('native warm resource guard while framing')

try:
 fd=os.open(OD/'queue',os.O_WRONLY|os.O_NONBLOCK)
 try:write_complete(fd,request.encode(),pipe_buf,write_state,frame_check)
 finally:os.close(fd)
 sent=True
 while True:
  assert identity(opid)==old
  rr=rows();tail=oldlog.read_bytes()[offset:].decode()
  marker=complete_lines(Q/'child-identity.txt',4);active=complete_lines(OD/'active.pid',1)
  if child is None and marker is not None and active is not None:
   assert len(marker)==4
   pid=int(marker[0]);assert marker==[str(pid),str(opid),'expected_pgid='+str(pid),d['nonce']]
   assert (OD/'active.pid').read_text()==str(pid)+'\n'
   child=record_new(pid,opid);report['child_identity']=child
  # The admission module blocks until the exact PID/start/PGID has been checked.
  if child is not None and not acked:
   assert present(child) and (OD/'active.pid').read_text()==str(child['pid'])+'\n'
   try:fd=os.open(Q/'ack',os.O_WRONLY|os.O_NONBLOCK)
   except OSError as e:
    if e.errno!=6:raise
   else:
    try:
     ack=d['nonce']+':'+str(child['pid'])+'\n';assert os.write(fd,ack.encode())==len(ack)
    finally:os.close(fd)
    acked=True;report['acknowledged_identity']=child
  # Discover the warm child even in the interval before it writes server.pid.
  if child is not None:
   for r in rr:
    if r['ppid']==child['pid'] and r['pid']not in observed:
     if r['pgid']==r['pid']:
      candidate=record_new(r['pid'],child['pid'])
      assert newparent is None or newparent==candidate
      newparent=candidate;report['new_parent_identity']=candidate
   newpidlines=complete_lines(ND/'server.pid',1)
   if newpidlines is not None:
    pid=int(newpidlines[0])
    if newparent is None:newparent=record_new(pid)
    assert newparent['pid']==pid
    if (ND/'origin.txt').exists():
     assert (ND/'origin.txt').read_text().splitlines()==[str(child['pid']),str(pid),str(pid),d['nonce']]
  tracked=[r for r in rr if (child and r['pgid']==child['pgid'])or(newparent and r['pgid']==newparent['pgid'])]
  # Also count the brief fork-before-setsid interval once, by PID.
  if child:
   tracked={r['pid']:r for r in tracked}
   for r in rr:
    if r['ppid']==child['pid']:tracked[r['pid']]=r
   tracked=list(tracked.values())
  h=host();rss=sum(r['rss_kib']for r in tracked);peak=max(peak,rss);minfree=min(minfree,h['actual_free_kib']);minpct=min(minpct,h['pressure_free_percent'])
  sample=dict(seconds=round(time.monotonic()-start,3),new_groups_rss_kib=rss,host=h,processes=tracked);samples.append(sample)
  if rss>1048576 or h['actual_free_kib']<2097152 or h['pressure_free_percent']<20:
   stop=sample;raise RuntimeError('native warm resource guard')
  for bad in d['forbidden_markers']:assert bad not in tail,('failure marker',bad)
  if child is not None and not present(child) and not(OD/'active.pid').exists():
   assert acked
   # File removal and exit/READY publication are distinct source operations.
   # Absence alone never accepts a replay: wait for the complete old-parent
   # success boundary and new-parent READY under the same running deadline.
   completed=(tail.count('[NATIVE FRESH TABLE INPUTS CHILD EXIT] 0')==1 and
              tail.count('[NATIVE FRESH TABLE INPUTS PASS]')==1 and
              tail.count('[NATIVE FRESH TABLE INPUTS READY]')==1)
   if completed and newparent is not None and (ND/'session.log').exists()and '[NATIVE TABLE MODEL READY]'in (ND/'session.log').read_text():break
  time.sleep(.1)
 assert child is not None and newparent is not None and acked
 tail=oldlog.read_bytes()[offset:].decode();newtext=(ND/'session.log').read_text()
 assert tail.count('[NATIVE FRESH TABLE INPUTS READY]')==1 and tail.count('[NATIVE TABLE MODEL SERVER STARTED] '+str(newparent['pid']))==1
 assert tail.count('[NATIVE TABLE MODEL ADMITTED] '+str(child['pid'])+' '+d['nonce'])==1
 for marker in d['required_fresh_log_markers']:assert tail.count(marker)==1,(marker,tail.count(marker))
 assert tail.index('[NATIVE TABLE MODEL ADMITTED]')<tail.index('[NATIVE TABLE MODEL EXPORT AUDIT PASS]')<tail.index('[NATIVE TABLE MODEL SERVER STARTED]')<tail.index('[NATIVE FRESH TABLE INPUTS PASS]')<tail.index('[NATIVE FRESH TABLE INPUTS CHILD EXIT] 0')<tail.index('[NATIVE FRESH TABLE INPUTS READY]')
 exports=re.findall(r'^\[NATIVE TABLE MODEL EXPORT\] (\S+) ([0-9a-f]+)$',tail,re.M);assert[n for n,_ in exports]==d['expected_exports']
 ledger=[]
 for name,value in exports:
  b=bytes.fromhex(value);assert b and b.decode();ledger.append(dict(name=name,hypotheses=[],conclusion_hex=value,conclusion_sha256=hashlib.sha256(b).hexdigest(),encoding='native_export_term-v1'))
 assert newtext.count('[NATIVE TABLE MODEL BASELINE] units='+str(len(d['expected_baseline_units']))+' nonce='+d['nonce'])==1
 assert newtext.count('[NATIVE TABLE MODEL READY]')==1
 assert (ND/'baseline-units.txt').read_text().splitlines()==d['expected_baseline_units']
 assert stat.S_ISFIFO((ND/'queue').stat().st_mode)and not(ND/'active.pid').exists()
 assert (ND/'origin.txt').read_text().splitlines()==[str(child['pid']),str(newparent['pid']),str(newparent['pgid']),d['nonce']]
 for p,h in d['pinned_files'].items():assert sha(p)==h,('input changed',p)
 assert identity(opid)==old and identity(newparent['pid'])==newparent and not present(child)
 rr=rows()
 for ident in [old,newparent]:
  group=[r for r in rr if r['pgid']==ident['pgid']];assert len(group)==1 and group[0]['pid']==ident['pid']and group[0]['state'].startswith('S'),group
  assert not any(r['ppid']==ident['pid']for r in rr)
 assert not(OD/'active.pid').exists()
 (Q/'target.log').write_text(tail);(Q/'export-ledger.json').write_text(json.dumps(ledger,indent=2)+'\n')
 report.update(status='native_table_model_proof_ready_pending_independent_review',new_parent_retained=True,child_actual_exit_verified=True,
   request_write_state=write_state,request_bytes=len(request.encode()),pipe_buf=pipe_buf,request_frame_complete=True,
   new_parent_identity=newparent,old_parent_identity=old,new_baseline_units=d['expected_baseline_units'],
   baseline_sha256=sha(ND/'baseline-units.txt'),new_session_log=str(ND/'session.log'),new_session_log_bytes=(ND/'session.log').stat().st_size,
   new_session_log_sha256=sha(ND/'session.log'),target_log=str(Q/'target.log'),target_log_sha256=sha(Q/'target.log'),
   export_ledger=str(Q/'export-ledger.json'),export_ledger_sha256=sha(Q/'export-ledger.json'),closed_exports=3,
   source_axioms=3,new_groups=observed,elapsed_seconds=round(time.monotonic()-start,3),samples=samples,
   peak_new_groups_rss_kib=peak,minimum_actual_free_kib=minfree,minimum_pressure_free_percent=minpct,
   cleanup=[],guard_stop=None,exception=None)
 (Q/'checkpoint.json').write_text(json.dumps(report,indent=2)+'\n');keep=True
except BaseException:error=traceback.format_exc()
finally:
 signal.setitimer(signal.ITIMER_REAL,0)
 # A pending handler can raise immediately after the terminal write. The
 # signal-masked accounting determines cleanup even before sent=True executes.
 sent=write_state['offset']==len(request.encode())
 if not keep:
  # Admission blocks before proof work. Give its exact marker/active-PID pair a
  # bounded chance to appear even if monitoring failed immediately after enqueue.
  until=time.monotonic()+5
  while sent and child is None and time.monotonic()<until:
   try:discover_for_cleanup()
   except BaseException:discovery_errors.append(traceback.format_exc())
   if child is not None:break
   time.sleep(.1)
  try:discover_for_cleanup()
  except BaseException:discovery_errors.append(traceback.format_exc())
  # Signal only exact authenticated request/warm groups. The old parent is never
  # included. Recheck birth+command immediately before any signal (PID reuse).
  for pid,ident in reversed(list(observed.items())):
   try:
    if present(ident):
     assert pid==ident['pgid']and pid!=opid
     cleanup.append(dict(identity=ident,signal='SIGTERM'));os.killpg(pid,signal.SIGTERM)
     end=time.monotonic()+5
     while present(ident)and time.monotonic()<end:time.sleep(.1)
     if present(ident):
      cleanup.append(dict(identity=ident,signal='SIGKILL'));os.killpg(pid,signal.SIGKILL)
      end=time.monotonic()+5
      while present(ident)and time.monotonic()<end:time.sleep(.1)
   except ProcessLookupError:pass
   except BaseException:error=(error or'')+'\nCLEANUP FAILURE\n'+traceback.format_exc()
  # The warm fork can finish publishing its PID just after the target group
  # exits. Its exact STARTED marker/origin identifies it independently of PPID.
  until=time.monotonic()+2
  while sent and time.monotonic()<until:
   try:
    discover_for_cleanup()
    if newparent is not None and present(newparent):
     pid=newparent['pid'];assert pid!=opid and pid==newparent['pgid']
     cleanup.append(dict(identity=newparent,signal='SIGTERM',late_warm_discovery=True))
     os.killpg(pid,signal.SIGTERM)
     end=time.monotonic()+5
     while present(newparent)and time.monotonic()<end:time.sleep(.1)
     if present(newparent):
      cleanup.append(dict(identity=newparent,signal='SIGKILL',late_warm_discovery=True));os.killpg(pid,signal.SIGKILL)
      end=time.monotonic()+5
      while present(newparent)and time.monotonic()<end:time.sleep(.1)
   except ProcessLookupError:pass
   except BaseException:discovery_errors.append(traceback.format_exc())
   time.sleep(.1)
  end=time.monotonic()+5
  while (OD/'active.pid').exists()and time.monotonic()<end:time.sleep(.1)
  report.update(status='native_table_model_proof_failed_or_guarded',new_parent_retained=False,request_sent=sent,
    request_write_state=write_state,request_bytes=len(request.encode()),pipe_buf=pipe_buf,
    queue_cleanliness='unaccepted_partial_request'if 0<write_state['offset']<len(request.encode())else'failure_boundary_requires_review',
    child_acknowledged=acked,new_groups=observed,guard_stop=stop,exception=error,cleanup=cleanup,discovery_errors=discovery_errors,samples=samples,
    elapsed_seconds=round(time.monotonic()-start,3),peak_new_groups_rss_kib=peak,
    minimum_actual_free_kib=minfree,minimum_pressure_free_percent=minpct,
    remaining_authenticated_new_processes=[v for v in observed.values()if present(v)],
    old_active_file_exists=(OD/'active.pid').exists())
  (Q/'target.log').write_bytes(oldlog.read_bytes()[offset:]);report['target_log']=str(Q/'target.log');report['target_log_sha256']=sha(Q/'target.log')
  (Q/'checkpoint.json').write_text(json.dumps(report,indent=2)+'\n')
p=Q/'checkpoint.json';print(json.dumps(dict(status=report['status'],checkpoint=str(p),sha256=sha(p),child=child,
 new_parent=newparent,new_parent_retained=keep,elapsed_seconds=report['elapsed_seconds'],peak_new_groups_rss_kib=peak,
 minimum_actual_free_kib=minfree,minimum_pressure_free_percent=minpct)),flush=True)
raise SystemExit(0 if keep else 1)
