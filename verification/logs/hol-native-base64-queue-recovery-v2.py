"""Reviewed no-proof recovery of one unterminated FIFO request.
Never writes the admission ACK; never signals a retained parent.
"""
from pathlib import Path
import argparse,hashlib,json,os,re,signal,stat,subprocess,time,traceback
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for chunk in iter(lambda:f.read(1048576),b''):h.update(chunk)
 return h.hexdigest()
ap=argparse.ArgumentParser();ap.add_argument('--proposal-sha256',required=True);ap.add_argument('--run-reviewed',action='store_true');a=ap.parse_args()
P=L/'hol-native-base64-queue-recovery-proposal-v2.json';assert sha(P)==a.proposal_sha256;d=json.loads(P.read_text());assert sha(__file__)==d['runner_sha256']
assert d['limits']==dict(seconds=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=3145728)
for p,h in d['pinned_files'].items():assert sha(p)==h,('changed pin',p)
old=d['parent_identity'];pid=old['pid'];D=Path(d['parent_session_directory']);Q=Path(d['failed_request_directory']);O=Path(d['recovery_directory']);oldlog=D/'session.log'
request=Path(d['request_file']).read_bytes();suffix=d['suffix_ascii'].encode();admission=request.split(b'\t')[0]
assert len(request)==9348 and request.endswith(b'\n')and request.count(b'\n')==1
for n in range(len(request)):
 line=request[:n]+suffix;paths=line[:-1].split(b'\t');assert line.count(b'\n')==1 and all(p and p.startswith(b'/')for p in paths)
 assert paths[0]==admission or(paths[0].endswith(b'/')and paths[0]==request[:n]+suffix[:-1])
assert suffix.endswith(b'/\n')and suffix.startswith(b'/')
def rows():
 raw=subprocess.check_output(['/bin/ps','-axo','pid=,ppid=,pgid=,rss=,state=,comm='],text=True,timeout=10)
 return [dict(pid=int(s[0]),ppid=int(s[1]),pgid=int(s[2]),rss_kib=int(s[3]),state=s[4],command=s[5])for line in raw.splitlines()if len(s:=line.split(None,5))==6]
def identity(p):
 rr=[r for r in rows()if r['pid']==p];assert len(rr)==1
 born=subprocess.check_output(['/bin/ps','-p',str(p),'-o','lstart='],text=True,timeout=10).strip()
 cmd=subprocess.check_output(['/bin/ps','-p',str(p),'-o','command='],text=True,timeout=10).strip()
 assert born and cmd;return dict(pid=p,pgid=rr[0]['pgid'],start_lstart=born,command=cmd)
def present(ident):
 rr=[r for r in rows()if r['pid']==ident['pid']]
 if not rr:
  assert not any(r['pid']==ident['pid']for r in rows());return False
 try:now=identity(ident['pid'])
 except (AssertionError,subprocess.CalledProcessError):
  if any(r['pid']==ident['pid']for r in rows()):raise
  assert not any(r['pid']==ident['pid']for r in rows());return False
 assert now==ident,('PID identity changed',ident,now);return True
def host():
 v=subprocess.check_output(['/usr/bin/vm_stat'],text=True,timeout=10);page=int(re.search(r'page size of (\d+) bytes',v).group(1));count=int(re.search(r'^Pages free:\s+(\d+)\.',v,re.M).group(1))
 q=subprocess.check_output(['/usr/bin/memory_pressure','-Q'],text=True,timeout=10)
 return dict(actual_free_kib=count*page//1024,pressure_free_percent=int(re.search(r'free percentage: (\d+)%',q).group(1)))
def complete(path,count):
 if not path.exists():return None
 s=path.read_text()
 if not s.endswith('\n')or len(s.splitlines())<count:return None
 out=s.splitlines();assert len(out)==count;return out
assert identity(pid)==old and not(D/'active.pid').exists()
rr=rows();assert not any(r['ppid']==pid for r in rr)
assert not(Q/'child-identity.txt').exists();assert stat.S_ISFIFO((Q/'ack').stat().st_mode)
assert stat.S_ISFIFO((D/'queue').stat().st_mode);pipe_buf=os.pathconf(D/'queue','PC_PIPE_BUF');assert len(suffix)<=pipe_buf
assert sha(D/'baseline-units.txt')==d['baseline_sha256']
assert sha(oldlog)==d['parent_log_before_sha256']
initial=host();assert initial['actual_free_kib']>=3145728 and initial['pressure_free_percent']>=20,initial
if not a.run_reviewed:
 print(json.dumps(dict(status='recovery_inputs_verified_queue_still_unclean_no_write',parent=old,host=initial,possible_prefixes=len(request),suffix_bytes=len(suffix),pipe_buf=pipe_buf)));raise SystemExit(0)
assert not O.exists();O.mkdir();offset=oldlog.stat().st_size;start=time.monotonic();written=0;write_calls=[];child=None;candidate=None;actions=[];samples=[];stop=None;error=None;passed=False;peak=0;minimum=initial['actual_free_kib'];pct=initial['pressure_free_percent']
def expired(signum,frame):raise TimeoutError('reviewed queue recovery deadline')
def interrupted(signum,frame):raise RuntimeError('queue recovery interrupted')
signal.signal(signal.SIGALRM,expired);signal.signal(signal.SIGTERM,interrupted);signal.setitimer(signal.ITIMER_REAL,30)
def discover():
 global child,candidate
 active=complete(D/'active.pid',1)
 if active is None:return
 cp=int(active[0]);assert cp not in d['retained_native_pids']and cp!=os.getpid()
 rr=[r for r in rows()if r['pid']==cp]
 if not rr:return
 try:ident=identity(cp)
 except (AssertionError,subprocess.CalledProcessError):
  if any(r['pid']==cp for r in rows()):raise
  return
 assert ident['pgid'] in [pid,cp] and rr[0]['ppid']==pid and ident['command']==old['command']
 # active.pid may precede child setsid. Authenticate birth/parent/command
 # immediately, but never signal the inherited retained-parent process group.
 stable={k:ident[k] for k in ['pid','start_lstart','command']}
 if candidate is not None:assert candidate==stable
 candidate=stable
 if ident['pgid']==pid:return
 if child is not None:assert child==ident
 marker=complete(Q/'child-identity.txt',4)
 if marker is not None:assert marker==[str(cp),str(pid),'expected_pgid='+str(cp),d['admission_nonce']]
 child=ident

def monitor():
 global peak,minimum,pct,stop
 assert identity(pid)==old
 discover();rr=rows();tracked=[r for r in rr if (child and r['pgid']==child['pgid'])or(candidate and r['pid']==candidate['pid'])]
 h=host();rss=sum(r['rss_kib']for r in tracked);peak=max(peak,rss);minimum=min(minimum,h['actual_free_kib']);pct=min(pct,h['pressure_free_percent'])
 sample=dict(seconds=round(time.monotonic()-start,3),rss_kib=rss,host=h,processes=tracked);samples.append(sample)
 if rss>1048576 or h['actual_free_kib']<2097152 or h['pressure_free_percent']<20:stop=sample;raise RuntimeError('recovery resource guard')

def candidate_present():
 if candidate is None:return None
 rr=[r for r in rows()if r['pid']==candidate['pid']]
 if not rr:
  assert not any(r['pid']==candidate['pid']for r in rows());return None
 try:ident=identity(candidate['pid'])
 except (AssertionError,subprocess.CalledProcessError):
  if any(r['pid']==candidate['pid']for r in rows()):raise
  assert not any(r['pid']==candidate['pid']for r in rows());return None
 assert {k:ident[k]for k in candidate}==candidate
 assert rr[0]['ppid']==pid and ident['pgid']in[pid,candidate['pid']]
 return ident

def terminate_child(reason):
 # Even before setsid, the exact new child can be terminated by PID only.
 # Once setsid is observed, its private group can be reaped. Parent PID/PGID
 # is excluded from every signal; identity is refreshed before each signal.
 for sig in [signal.SIGTERM,signal.SIGKILL]:
  ident=candidate_present()
  if ident is None:return
  cp=ident['pid'];assert cp not in d['retained_native_pids']and cp!=os.getpid()
  private=ident['pgid']==cp
  actions.append(dict(identity=ident,signal=signal.Signals(sig).name,reason=reason,scope='new_child_group'if private else'new_child_pid_before_setsid'))
  try:
   if private:os.killpg(cp,sig)
   else:os.kill(cp,sig)
  except ProcessLookupError:
   assert candidate_present()is None
  end=time.monotonic()+3
  while candidate_present()is not None and time.monotonic()<end:time.sleep(.05)
 assert candidate_present()is None, 'new recovery child did not exit'

try:
 fd=os.open(D/'queue',os.O_WRONLY|os.O_NONBLOCK)
 try:
  while written<len(suffix):
   monitor()
   try:n=os.write(fd,suffix[written:])
   except (InterruptedError,BlockingIOError):time.sleep(.05);continue
   assert 0<=n<=len(suffix)-written;write_calls.append(dict(offset=written,count=n));written+=n
   if n==0:time.sleep(.05)
 finally:os.close(fd)
 while True:
  monitor()
  # The ACK FIFO is NEVER opened or written here. Exact admission stays blocked
  # before any proof load; an incomplete first path fails before admission.
  if candidate is not None:terminate_child('abort framed no-proof recovery child without ACK')
  tail=oldlog.read_bytes()[offset:].decode()
  for forbidden in ['VERIFIED]','[NATIVE BASE64 ADMITTED]','[NATIVE BASE64 EXPORT','[NATIVE BASE64 SERVER STARTED]','[NATIVE BASE32 PASS]']:
   assert forbidden not in tail,('unexpected proof or successful target marker',forbidden)
  ends=re.findall(r'^\[NATIVE BASE32 CHILD (EXIT|SIGNAL)\] (-?\d+)\n',tail,re.M)
  if len(ends)==1 and tail.count('[NATIVE BASE32 READY]')==1 and not(D/'active.pid').exists():
   assert ends[0][0]=='SIGNAL'or int(ends[0][1])!=0
   if candidate is not None:assert candidate_present()is None
   rr=rows();assert not any(r['ppid']==pid for r in rr)
   group=[r for r in rr if r['pgid']==pid];assert len(group)==1 and group[0]['pid']==pid and group[0]['state'].startswith('S')
   assert identity(pid)==old and sha(D/'baseline-units.txt')==d['baseline_sha256'];passed=True;break
  assert len(ends)<=1
  time.sleep(.05)
except BaseException:error=traceback.format_exc()
finally:
 signal.setitimer(signal.ITIMER_REAL,0)
 if not passed:
  try:
   until=time.monotonic()+5
   # A completed frame may fork after the exception. Observe the authenticated
   # new child or old failure/READY boundary before declaring cleanup complete.
   while True:
    discover()
    if candidate is not None:terminate_child('failure cleanup of exact new recovery child')
    tail_now=oldlog.read_bytes()[offset:].decode()
    if '[NATIVE BASE32 READY]'in tail_now and not(D/'active.pid').exists():break
    if time.monotonic()>=until:raise RuntimeError('recovery cleanup boundary not observed')
    time.sleep(.05)
  except BaseException:error=(error or'')+'\nCLEANUP FAILURE\n'+traceback.format_exc()
  until=time.monotonic()+5
  while(D/'active.pid').exists()and time.monotonic()<until:time.sleep(.05)
 tail=oldlog.read_bytes()[offset:];(O/'recovery.log').write_bytes(tail)
 report=dict(status='no_proof_queue_recovery_ready_pending_independent_review'if passed else'queue_recovery_failed_queue_cleanliness_unaccepted',proposal_sha256=a.proposal_sha256,
  parent_identity=old,child_identity=child,child_stable_identity=candidate,actual_child_exit_verified=passed,queue_clean=passed,proof_modules_loaded=False if passed else'not accepted',ack_never_written=True,
  suffix_bytes=len(suffix),bytes_written=written,write_calls=write_calls,pipe_buf=pipe_buf,signals=actions,retained_parents_never_signalled=True,all_linux_parents_untouched=True,
  old_log_offset=offset,recovery_log=str(O/'recovery.log'),recovery_log_sha256=sha(O/'recovery.log'),baseline_sha256=sha(D/'baseline-units.txt'),
  elapsed_seconds=round(time.monotonic()-start,3),peak_child_rss_kib=peak,minimum_actual_free_kib=minimum,minimum_pressure_free_percent=pct,
  guard_stop=stop,exception=error,samples=samples,remaining_authenticated_child=candidate_present(),old_active_file_exists=(D/'active.pid').exists())
 (O/'checkpoint.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(dict(status=report['status'],checkpoint=str(O/'checkpoint.json'),sha256=sha(O/'checkpoint.json'),elapsed_seconds=report['elapsed_seconds'],child=child,queue_clean=passed,proof_modules_loaded=report['proof_modules_loaded'],exception=error)),flush=True)
raise SystemExit(0 if passed else 1)
