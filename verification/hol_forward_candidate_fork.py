from pathlib import Path
import time,sys,os,signal,json
B=Path('/tmp/conleche-field-debug');log=B/'forward-candidate-debug.log'
sha=lambda p:__import__('hashlib').sha256(p.read_bytes()).hexdigest()
receipt=Path('/work/port/verification/logs/hol-forward-candidate-bootstrap-checkpoint.json')
assert sha(receipt)=='98db21222f47890edb35e7de0dde536bfce13519010f4145f46c99b681e1ca38'
state=json.loads(receipt.read_text())
parent=int((B/'forward-candidate-server.pid').read_text());assert parent==state['parent_pid']==53134
assert Path('/proc/'+str(parent)).exists(),'retained Candidate parent is absent'
assert sha(B/'kernel')==state['kernel_sha256']
assert sha(Path('/tmp/hol-forward-candidate-baseline-units.txt'))==state['baseline_sha256']
assert not (B/'forward-candidate-active.pid').exists()
offset=log.stat().st_size;start=time.time();seen='';peak=0
with (B/'forward-candidate-queue').open('w')as f:f.write(' '.join(str(B/(n.lower()+'.cmo'))for n in sys.argv[1:])+'\n')
while True:
 with log.open()as f:f.seek(offset);new=f.read();offset=f.tell()
 seen+=new
 if '[FORWARD CANDIDATE READY]'in seen:break
 p=B/'forward-candidate-active.pid'
 if p.exists():
  try:
   pid=int(p.read_text());rss=int(Path('/proc/'+str(pid)+'/status').read_text().split('VmRSS:')[1].split()[0]);peak=max(peak,rss)
   available=int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0])
   if rss>1048576 or available<2097152 or time.time()-start>90:
    os.kill(pid,signal.SIGTERM);seen+='\n[FORWARD CANDIDATE GUARD STOP] rss='+str(rss)+' available='+str(available)+'\n';break
  except (FileNotFoundError,ProcessLookupError,IndexError):pass
 time.sleep(.15)
print('[FORWARD CANDIDATE TARGETS] '+' '.join(sys.argv[1:])+' elapsed='+str(round(time.time()-start,2))+' peakKiB='+str(peak))
print(seen)
sys.exit(0 if '[FORWARD CANDIDATE PASS]'in seen else 1)
