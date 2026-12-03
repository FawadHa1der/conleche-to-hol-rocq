from pathlib import Path
import time,sys,os,signal,json
B=Path('/tmp/conleche-field-debug');log=B/'forward-ambient-debug.log'
sha=lambda p:__import__('hashlib').sha256(p.read_bytes()).hexdigest()
receipt=Path('/work/port/verification/logs/hol-forward-ambient-bootstrap-checkpoint.json')
assert sha(receipt)=='e23a5fea998bfe58abfa58c3f16aefbf7c9d8bf151fd346d46ea6e6a521a8fcb'
state=json.loads(receipt.read_text())
parent=int((B/'forward-ambient-server.pid').read_text());assert parent==state['parent_pid']==65688
assert Path('/proc/'+str(parent)).exists(),'retained Ambient parent is absent'
assert sha(B/'kernel')==state['kernel_sha256']
assert sha(Path('/tmp/hol-forward-ambient-baseline-units.txt'))==state['baseline_sha256']
def check_identity():
 assert Path('/proc/'+str(parent)+'/cmdline').read_bytes()==b'ocamlrun\x00/tmp/conleche-field-debug/kernel\x00'
 assert int(Path('/proc/'+str(parent)+'/stat').read_text().rpartition(') ')[2].split()[19])==11620172
 for ext,expected in state['server_objects'].items():assert sha(B/('forward_ambient_server'+ext))==expected
 assert not (B/'forward-ambient-active.pid').exists()
 assert not Path('/proc/'+str(parent)+'/task/'+str(parent)+'/children').read_text().strip()
check_identity()
order=Path('/tmp/hol-forward-ambient-target-order.txt').read_text().split()
assert order==sys.argv[1:]
assert all(sha(Path(p))==h for p,h in json.loads(Path('/tmp/hol-forward-ambient-target-hashes.json').read_text()).items())
available_before_queue=int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0])
assert available_before_queue>=2097152, 'Memory admission floor not met before queue: '+str(available_before_queue)
offset=log.stat().st_size;start=time.time();seen='';peak=0;min_available=available_before_queue
with (B/'forward-ambient-queue').open('w')as f:f.write(' '.join(str(B/(n.lower()+'.cmo'))for n in sys.argv[1:])+'\n')
while True:
 with log.open()as f:f.seek(offset);new=f.read();offset=f.tell()
 seen+=new
 if '[FORWARD AMBIENT READY]'in seen:break
 p=B/'forward-ambient-active.pid'
 if p.exists():
  try:
   pid=int(p.read_text());rss=int(Path('/proc/'+str(pid)+'/status').read_text().split('VmRSS:')[1].split()[0]);peak=max(peak,rss)
   available=int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0]);min_available=min(min_available,available)
   if rss>1048576 or available<2097152 or time.time()-start>90:
    os.kill(pid,signal.SIGTERM);seen+='\n[FORWARD AMBIENT GUARD STOP] rss='+str(rss)+' available='+str(available)+'\n';break
  except (FileNotFoundError,ProcessLookupError,IndexError):pass
 time.sleep(.15)
print('[FORWARD AMBIENT TARGETS] '+' '.join(sys.argv[1:])+' elapsed='+str(round(time.time()-start,2))+' peakKiB='+str(peak)+' minAvailableKiB='+str(min_available))
print(seen)
for _ in range(100):
 if not (B/'forward-ambient-active.pid').exists() and not Path('/proc/'+str(parent)+'/task/'+str(parent)+'/children').read_text().strip():break
 time.sleep(.1)
check_identity()
sys.exit(0 if '[FORWARD AMBIENT PASS]'in seen else 1)
