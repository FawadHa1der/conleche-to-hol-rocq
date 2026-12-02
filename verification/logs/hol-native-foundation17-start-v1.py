"""Separately reviewed native foundation restoration. No Linux parent commands.
A successful startup deliberately retains one idle, exactly identified native
server; failed startup terminates/reaps only its newly created process group.
This runner never writes a target request to the native FIFO.
"""
from pathlib import Path
import argparse,datetime,hashlib,json,os,platform,re,signal,stat,subprocess,time,traceback
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
ap=argparse.ArgumentParser();ap.add_argument('--proposal-sha256',required=True);ap.add_argument('--start-reviewed',action='store_true');a=ap.parse_args()
p=L/'hol-native-foundation17-start-proposal-v1.json';assert sha(p)==a.proposal_sha256
d=json.loads(p.read_text());assert sha(__file__)==d['runner_sha256']
assert d['limits']==dict(seconds=180,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=3145728)
for p,h in d['pinned_files'].items():assert sha(p)==h,('changed input',p)
assert len(d['initial_objects'])==18 and len(d['expected_exports'])==416
assert len(d['expected_baseline_units'])==75

def host():
 v=subprocess.check_output(['/usr/bin/vm_stat'],text=True,timeout=10)
 page=int(re.search(r'page size of (\d+) bytes',v).group(1));count=int(re.search(r'^Pages free:\s+(\d+)\.',v,re.M).group(1))
 q=subprocess.check_output(['/usr/bin/memory_pressure','-Q'],text=True,timeout=10)
 return dict(actual_free_kib=count*page//1024,pressure_free_percent=int(re.search(r'free percentage: (\d+)%',q).group(1)))

def rows():
 raw=subprocess.check_output(['/bin/ps','-axo','pid=,ppid=,pgid=,rss=,state=,comm='],text=True,timeout=10)
 return [dict(pid=int(s[0]),ppid=int(s[1]),pgid=int(s[2]),rss_kib=int(s[3]),state=s[4],command=s[5])
   for line in raw.splitlines()if len(s:=line.split(None,5))==6]

def identity(pid):
 born=subprocess.check_output(['/bin/ps','-p',str(pid),'-o','lstart='],text=True,timeout=10).strip()
 cmd=subprocess.check_output(['/bin/ps','-p',str(pid),'-o','command='],text=True,timeout=10).strip()
 rr=[x for x in rows()if x['pid']==pid];assert len(rr)==1 and born and cmd
 return dict(pid=pid,pgid=rr[0]['pgid'],start_lstart=born,command=cmd)

initial=host();assert initial['actual_free_kib']>=3145728 and initial['pressure_free_percent']>=20,initial
assert any(x['pgid']==os.getpgrp()for x in rows()),'monitor invisible'
if not a.start_reviewed:
 print(json.dumps(dict(status='pins_monitors_verified_no_session_started',host=initial)));raise SystemExit(0)
D=Path(d['session_directory']);assert not D.exists();D.mkdir(parents=True)
initial_text=''.join(x+'\n'for x in d['initial_objects']);(D/'initial-objects.txt').write_text(initial_text)
assert sha(D/'initial-objects.txt')==d['initial_objects_file_sha256']
command=d['command']+[str(D)];log=D/'session.log';checkpoint=D/'startup-checkpoint.json'
env=dict(os.environ)
for k in ['CAML_LD_LIBRARY_PATH','OCAMLLIB','CAMLLIB','OCAMLPATH','OCAMLRUNPARAM','HOLLIGHT_LOAD_PATH','HOLLIGHT_DIR',
 'LD_LIBRARY_PATH','DYLD_LIBRARY_PATH','DYLD_INSERT_LIBRARIES','OCAMLPARAM','OCAML_TOPLEVEL_PATH','CAML_DEBUG_FILE',
 'DYLD_FALLBACK_LIBRARY_PATH','DYLD_FRAMEWORK_PATH','DYLD_FALLBACK_FRAMEWORK_PATH']:
 env.pop(k,None)
env.update(d['environment'])
proc=None;keep=False;error=None;stop=None;cleanup=[];samples=[];peak=0;minfree=initial['actual_free_kib'];minpct=initial['pressure_free_percent'];born=None
start=time.monotonic()
report=dict(status='not_passed',proposal_sha256=a.proposal_sha256,platform=platform.platform(),machine=platform.machine(),
 command=command,environment=d['environment'],limits=d['limits'],initial_host_sample=initial,
 initial_objects=d['initial_objects'],initial_objects_file_sha256=d['initial_objects_file_sha256'],
 no_target_request_sent=True,linux_parents_untouched=True,persistent_server_retained=False)

def interrupted(signum,frame):raise RuntimeError('startup interrupted '+str(signum))
def expired(signum,frame):raise TimeoutError('native startup180second deadline')
signal.signal(signal.SIGTERM,interrupted);signal.signal(signal.SIGALRM,expired);signal.setitimer(signal.ITIMER_REAL,180)
try:
 with log.open('x')as out:
  proc=subprocess.Popen(command,cwd=d['cwd'],env=env,stdin=subprocess.DEVNULL,stdout=out,stderr=subprocess.STDOUT,start_new_session=True)
  report['pid']=proc.pid;born=identity(proc.pid);report['start_identity']=born
  while True:
   if proc.poll()is not None:raise RuntimeError('native server exited before acceptance: '+str(proc.returncode))
   allrows=rows();group=[x for x in allrows if x['pgid']==proc.pid]
   if not group:raise RuntimeError('active native server missing from process monitor')
   # Initial objects cannot spawn children. Future request children are separately
   # admitted and monitored by their own active.pid/setsid group, never this runner.
   descendants=[x for x in allrows if x['ppid']==proc.pid]
   if descendants:raise RuntimeError('unexpected initial-load child process: '+repr(descendants))
   h=host();rss=sum(x['rss_kib']for x in group);peak=max(peak,rss);minfree=min(minfree,h['actual_free_kib']);minpct=min(minpct,h['pressure_free_percent'])
   sample=dict(seconds=round(time.monotonic()-start,3),group_rss_kib=rss,host=h,processes=group);samples.append(sample)
   if rss>1048576 or h['actual_free_kib']<2097152 or h['pressure_free_percent']<20:
    stop=sample;raise RuntimeError('native startup resource guard')
   text=log.read_text()
   if '[NATIVE SESSION READY]'in text:break
   time.sleep(.2)
  # Startup proof phase is complete; postconditions run before we retain the process.
  assert not(D/'active.pid').exists()
  assert (D/'server.pid').read_text()==str(proc.pid)+'\n'
  assert stat.S_ISFIFO((D/'queue').stat().st_mode)
  baseline=(D/'baseline-units.txt').read_text().splitlines()
  assert baseline==d['expected_baseline_units'],dict(missing=sorted(set(d['expected_baseline_units'])-set(baseline)),extra=sorted(set(baseline)-set(d['expected_baseline_units'])))
  for marker in d['required_markers']:assert text.count(marker)==1,('marker mismatch',marker,text.count(marker))
  assert text.index('[NATIVE HOL CORE AUDIT PASS]')<text.index('[FOUNDATION AUDIT]')<text.index('[CHECKER FOUNDATION AUDIT]')<text.index('[NATIVE FOUNDATION EXPORT AUDIT PASS]')<text.index('[NATIVE SESSION READY]')
  for word in d['forbidden_markers']:assert word not in text,('failure marker',word)
  loads=re.findall(r'^\[NATIVE SESSION LOAD\] (.+)$',text,re.M);assert loads==d['initial_objects']
  exports=re.findall(r'^\[NATIVE FOUNDATION EXPORT\] (\S+) ([0-9a-f]+)$',text,re.M)
  assert [n for n,_ in exports]==d['expected_exports']
  ledger=[]
  for name,value in exports:
   raw=bytes.fromhex(value);assert raw and raw.decode('utf-8')
   ledger.append(dict(name=name,conclusion_encoding='native_export_term-v1; length-delimited HOL type/term constructors',
                      conclusion_sha256=hashlib.sha256(raw).hexdigest(),conclusion_hex=value,hypotheses=[]))
  exportpath=D/'export-ledger.json';exportpath.write_text(json.dumps(ledger,indent=2)+'\n')
  for p,h in d['pinned_files'].items():assert sha(p)==h,('input changed during startup',p)
  assert identity(proc.pid)==born,'server identity changed'
  finalrows=rows();group=[x for x in finalrows if x['pgid']==proc.pid]
  assert len(group)==1 and group[0]['pid']==proc.pid and group[0]['state'].startswith('S'),group
  assert not any(x['ppid']==proc.pid for x in finalrows)
  assert proc.poll()is None and not(D/'active.pid').exists()
  report.update(status='native_foundation17_baseline_ready_pending_independent_review',persistent_server_retained=True,
   baseline_units=baseline,baseline_sha256=sha(D/'baseline-units.txt'),export_count=len(ledger),
   export_ledger=str(exportpath),export_ledger_sha256=sha(exportpath),
   log=str(log),startup_log_sha256=sha(log),startup_log_bytes=log.stat().st_size,
   idle_identity=born,idle_process_group=group,queue=str(D/'queue'),no_active_child=True,
   observed_source_axioms=3,observed_foundation_exports=342,observed_checker_exports=74,
   elapsed_seconds=round(time.monotonic()-start,3),peak_group_rss_kib=peak,
   minimum_actual_free_kib=minfree,minimum_pressure_free_percent=minpct,samples=samples,
   guard_stop=None,exception=None,cleanup=[])
  checkpoint.write_text(json.dumps(report,indent=2)+'\n')
  keep=True
except BaseException:error=traceback.format_exc()
finally:
 signal.setitimer(signal.ITIMER_REAL,0)
 if not keep and proc is not None:
  try:
   rr=[x for x in rows()if x['pgid']==proc.pid]
   if rr or proc.poll()is None:
    cleanup.append(dict(signal='SIGTERM',rows=rr))
    try:os.killpg(proc.pid,signal.SIGTERM)
    except ProcessLookupError:pass
    end=time.monotonic()+5
    while time.monotonic()<end:
     proc.poll()
     if not any(x['pgid']==proc.pid for x in rows()):break
     time.sleep(.1)
    if any(x['pgid']==proc.pid for x in rows())or proc.poll()is None:
     cleanup.append(dict(signal='SIGKILL'))
     try:os.killpg(proc.pid,signal.SIGKILL)
     except ProcessLookupError:pass
   proc.wait(timeout=5)
  except BaseException:
   error=(error or'')+'\nCLEANUP FAILURE\n'+traceback.format_exc()
   try:os.killpg(proc.pid,signal.SIGKILL)
   except ProcessLookupError:pass
   try:proc.wait(timeout=5)
   except BaseException:error+='\nREAP FAILURE\n'+traceback.format_exc()
 if not keep:
  report.update(status='native_foundation17_start_failed_or_guarded',persistent_server_retained=False,
   elapsed_seconds=round(time.monotonic()-start,3),exit_code=proc.returncode if proc else None,
   guard_stop=stop,exception=error,cleanup=cleanup,samples=samples,peak_group_rss_kib=peak,
   minimum_actual_free_kib=minfree,minimum_pressure_free_percent=minpct,
   remaining_process_group=[x for x in rows()if proc and x['pgid']==proc.pid],
   log=str(log),log_sha256=sha(log)if log.exists()else None)
  checkpoint.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(dict(status=report['status'],checkpoint=str(checkpoint),sha256=sha(checkpoint),
 pid=proc.pid if proc else None,persistent_server_retained=keep,elapsed_seconds=report['elapsed_seconds'],
 peak_group_rss_kib=peak,minimum_actual_free_kib=minfree,minimum_pressure_free_percent=minpct)),flush=True)
raise SystemExit(0 if keep else 1)
