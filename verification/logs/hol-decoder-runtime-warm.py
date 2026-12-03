from pathlib import Path
import json,hashlib,subprocess,time,os,signal,datetime
r=Path('/work/port');b=Path('/tmp/conleche-field-debug');d=Path('/tmp/conleche-decoder-runtime');d.mkdir(exist_ok=True);sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();p=Path('/tmp/hol-decoder-runtime-preflight.json');j=json.loads(p.read_text());assert Path('/proc/'+str(j['parent_pid'])+'/status').exists()
def verify():
 assert sha(r/j['bootstrap_checkpoint'])==j['bootstrap_checkpoint_sha256']
 for e in j['entries']:
  for key in ['source','object','interface']:assert sha(Path(e[key]))==e[key+'_sha256'],(e['unit'],key)
  
  for origin in e['origins']:
   assert sha(r/origin['receipt'])==origin['receipt_sha256'];assert sha(r/origin['kernel_log'])==origin['kernel_log_sha256']
 for verifier in j['verifiers']:
  assert sha(r/verifier['path'])==verifier['sha256'];assert sha(r/verifier['checkpoint'])==verifier['checkpoint_sha256']
verify();server=(r/'verification/logs/hol-decoder-syntax-warm-server.ml').read_text().replace('decoder-syntax','decoder-runtime').replace('DECODER SYNTAX','DECODER RUNTIME');srv=d/'decoder_runtime_server.ml';srv.write_text(server)
assert not(b/'decoder-runtime-server.pid').exists(),'A selected server was already created; inspect before making another parent.'
subprocess.run(['ocamlc','-g','-I','+unix','-I','+dynlink','-c',str(srv)],check=True)
log=b/'decoder-syntax-debug.log';offset=log.stat().st_size;seen='';start=time.monotonic();peak=0;floor=1<<50
with(b/'decoder-syntax-queue').open('w')as f:f.write(' '.join([e['object']for e in j['entries']]+[str(srv.with_suffix('.cmo'))])+'\n')
while True:
 with log.open()as f:f.seek(offset);new=f.read();offset=f.tell()
 seen+=new
 if '[DECODER SYNTAX DEBUG READY]'in seen:break
 active=b/'decoder-syntax-active.pid'
 if active.exists():
  try:
   pid=int(active.read_text());rss=int(Path('/proc/'+str(pid)+'/status').read_text().split('VmRSS:')[1].split()[0]);av=int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0]);peak=max(peak,rss);floor=min(floor,av)
   if rss>1048576 or av<2097152 or time.monotonic()-start>180:os.kill(pid,signal.SIGTERM);seen+='\n[DECODER RUNTIME WARM RESOURCE STOP] '+json.dumps({'rss_kib':rss,'available_kib':av,'elapsed_seconds':round(time.monotonic()-start,2),'peak_kib':peak,'minimum_available_kib':floor})+'\n';break
  except(FileNotFoundError,ProcessLookupError,IndexError):pass
 time.sleep(.1)
elapsed=round(time.monotonic()-start,2);target=r/'verification/logs/hol-decoder-runtime-warm-target.log';target.write_text(seen);assert '[DECODER SYNTAX DEBUG PASS]'in seen and '[DECODER SYNTAX DEBUG FAIL]'not in seen,seen[-6000:];verify()
for e in j['entries']:
 for name in e['exports']:assert 'VERIFIED] '+name in seen,name
pid=int((b/'decoder-runtime-server.pid').read_text());status=Path('/proc/'+str(pid)+'/status').read_text();units=Path('/tmp/hol-decoder-runtime-baseline-units.txt').read_text().split();assert set(j['baseline_units'])|{e['unit']for e in j['entries']}<=set(units)
out={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'passed exact-source sealed selected-runtime and native-safe history foundation warm extension','lineage_limit':j['lineage_limit'],'scope':'Replayed 21 exact sealed units for executed selected records, runtime input/constructor fits, and the native-safe static history contract. Operational services and declaration closure remain open. This adds no new theorems and does not replace final fresh integrated source replay.','parent_pid':pid,'parent_rss_kib':int(status.split('VmRSS:')[1].split()[0]),'elapsed_seconds':elapsed,'peak_rss_kib':peak,'minimum_available_kib':floor,'baseline_units':units,'loaded_additions':[e['unit']for e in j['entries']],'source_receipts':j['entries'],'bootstrap_checkpoint':j['bootstrap_checkpoint'],'bootstrap_checkpoint_sha256':j['bootstrap_checkpoint_sha256'],'preflight_sha256':sha(p),'log':str(target.relative_to(r)),'log_sha256':sha(target),'server_source_sha256':sha(srv),'server_object_sha256':sha(srv.with_suffix('.cmo'))}
(r/'verification/logs/hol-decoder-runtime-warm-checkpoint.json').write_text(json.dumps(out,indent=2)+'\n');(r/'verification/logs/hol-decoder-runtime-warm-server.ml').write_bytes(srv.read_bytes());print('PASS runtime warm parent',pid,'units',len(units),'seconds',elapsed,'peak',peak,flush=True)
