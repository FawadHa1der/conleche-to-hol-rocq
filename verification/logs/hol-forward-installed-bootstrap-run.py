from pathlib import Path
import hashlib,json,subprocess,time,os,signal,sys
R=Path('/work/port');B=Path('/tmp/conleche-field-debug');L=R/'verification/logs';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
frozen=Path('/tmp/hol-forward-installed-frozen.json');d=json.loads(frozen.read_text())
def verify():
 for p,h in d['helper_sources'].items():assert sha(R/p)==h,p
 assert sha(B/'kernel')==d['kernel_sha256']
 for key in ['previous_checkpoint','server_source']:assert sha(R/d[key])==d[key+'_sha256']
 for n,rec in d['dependency_receipts'].items():
  assert sha(R/rec['checkpoint'])==rec['checkpoint_sha256'],n
  for ext,h in rec['objects'].items():assert sha(B/(n.lower()+ext))==h,(n,ext)
  assert sha(R/'hol-light'/(n.lower()+'.ml'))==rec['objects']['.ml'],n
verify()
server=B/'forward_installed_server.ml';assert not server.exists();server.write_bytes((R/d['server_source']).read_bytes())
O=subprocess.check_output(['ocamlc','-where'],text=True).strip();subprocess.run(['ocamlc','-g','-I',O+'/unix','-c',str(server)],check=True)
parent=int((B/'forward-classification-server.pid').read_text());assert parent==d['previous_parent_pid']and Path('/proc/'+str(parent)).exists()
log=B/'forward-classification-debug.log';offset=log.stat().st_size;seen='';peak=0;start=time.time()
with(B/'forward-classification-queue').open('w')as out:out.write(' '.join([str(B/(n.lower()+'.cmo'))for n in d['target_order']]+[str(server.with_suffix('.cmo'))])+'\n')
while True:
 with log.open()as f:f.seek(offset);new=f.read();offset=f.tell()
 seen+=new
 if '[FORWARD CLASSIFICATION READY]'in seen:break
 p=B/'forward-classification-active.pid'
 if p.exists():
  try:
   pid=int(p.read_text());rss=int(Path('/proc/'+str(pid)+'/status').read_text().split('VmRSS:')[1].split()[0]);peak=max(peak,rss)
   av=int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0])
   if rss>1048576 or av<2097152 or time.time()-start>180:
    os.kill(pid,signal.SIGTERM);seen+='\n[FORWARD INSTALLED BOOTSTRAP GUARD STOP]\n';break
  except(FileNotFoundError,ProcessLookupError,IndexError):pass
 time.sleep(.2)
passed='[FORWARD CLASSIFICATION PASS]'in seen and '[FORWARD INSTALLED SERVER STARTED]'in seen
print('[FORWARD INSTALLED BOOTSTRAP] elapsed='+str(round(time.time()-start,2))+' peakKiB='+str(peak)+' pass='+str(passed));print(seen)
if passed:
 for _ in range(50):
  if(B/'forward-installed-server.pid').exists()and Path('/tmp/hol-forward-installed-baseline-units.txt').exists():break
  time.sleep(.1)
 newpid=int((B/'forward-installed-server.pid').read_text());assert Path('/proc/'+str(newpid)).exists()
 baseline=Path('/tmp/hol-forward-installed-baseline-units.txt');loaded=set(baseline.read_text().split());assert set(d['baseline_units'])|set(d['target_order'])<=loaded
 verify()
 d.update(status='passed',parent_pid=newpid,seconds=round(time.time()-start,2),peak_rss_kib=peak,baseline_units=sorted(loaded),baseline_sha256=sha(baseline),extension_count=len(d['target_order']),frozen_preflight_sha256=sha(frozen),server_objects={e:sha(server.with_suffix(e))for e in ['.ml','.cmo','.cmi']})
 Path('/tmp/hol-forward-installed-bootstrap-result.json').write_text(json.dumps(d,indent=2)+'\n')
sys.exit(0 if passed else 1)
