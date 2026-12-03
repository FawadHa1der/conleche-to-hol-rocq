from pathlib import Path
import json,hashlib,subprocess,time,os,signal,datetime
r=Path('/work/port');b=Path('/tmp/conleche-field-debug');d=Path('/tmp/conleche-decoder-hypotheses');d.mkdir(exist_ok=True);sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();p=Path('/tmp/hol-decoder-hypotheses-preflight.json');j=json.loads(p.read_text());assert Path('/proc/'+str(j['parent_pid'])+'/status').exists()
saved_lifecycle=json.loads((r/'verification/logs/hol-decoder-retirement-54412.json').read_text())
saved=next(x for x in saved_lifecycle['preserved_after'] if x['pid']==j['parent_pid'])
proc=Path('/proc')/str(j['parent_pid']);stat=(proc/'stat').read_text().rsplit(')',1)[1].split()
assert int(stat[19])==saved['start_ticks']
assert (proc/'cmdline').read_bytes().replace(b'\0',b' ').decode()==saved['command']
assert all(not(t/'children').read_text().strip()for t in (proc/'task').iterdir())
assert int((b/'decoder-signatures-server.pid').read_text())==j['parent_pid']
assert not(b/'decoder-signatures-active.pid').exists()
def verify():
 assert sha(r/j['bootstrap_checkpoint'])==j['bootstrap_checkpoint_sha256']
 for e in j['entries']:
  for key in ['source','object','interface']:assert sha(Path(e[key]))==e[key+'_sha256'],(e['unit'],key)
  
  for origin in e['origins']:
   assert sha(r/origin['receipt'])==origin['receipt_sha256'];assert sha(r/origin['kernel_log'])==origin['kernel_log_sha256']
 for verifier in j['verifiers']:
  assert sha(r/verifier['path'])==verifier['sha256'];assert sha(r/verifier['checkpoint'])==verifier['checkpoint_sha256']
verify();server=(r/'verification/logs/hol-decoder-signatures-warm-server.ml').read_text().replace('decoder-signatures','decoder-hypotheses').replace('DECODER SIGNATURES','DECODER HYPOTHESES');srv=d/'decoder_hypotheses_server.ml';srv.write_text(server)
assert not(b/'decoder-hypotheses-server.pid').exists(),'A selected server was already created; inspect before making another parent.'
subprocess.run(['ocamlc','-g','-I','+unix','-I','+dynlink','-c',str(srv)],check=True)
log=b/'decoder-signatures-debug.log';offset=log.stat().st_size;seen='';start=time.monotonic();peak=0;floor=1<<50
with(b/'decoder-signatures-queue').open('w')as f:f.write(' '.join([e['object']for e in j['entries']]+[str(srv.with_suffix('.cmo'))])+'\n')
while True:
 with log.open()as f:f.seek(offset);new=f.read();offset=f.tell()
 seen+=new
 if '[DECODER SIGNATURES DEBUG READY]'in seen:break
 active=b/'decoder-signatures-active.pid'
 if active.exists():
  try:
   pid=int(active.read_text());rss=int(Path('/proc/'+str(pid)+'/status').read_text().split('VmRSS:')[1].split()[0]);av=int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0]);peak=max(peak,rss);floor=min(floor,av)
   if rss>1048576 or av<2097152 or time.monotonic()-start>180:os.kill(pid,signal.SIGTERM);seen+='\n[DECODER HYPOTHESES WARM RESOURCE STOP] '+json.dumps({'rss_kib':rss,'available_kib':av,'elapsed_seconds':round(time.monotonic()-start,2),'peak_kib':peak,'minimum_available_kib':floor})+'\n';break
  except(FileNotFoundError,ProcessLookupError,IndexError):pass
 time.sleep(.1)
elapsed=round(time.monotonic()-start,2);target=r/'verification/logs/hol-decoder-hypotheses-warm-target.log';target.write_text(seen);assert '[DECODER SIGNATURES DEBUG PASS]'in seen and '[DECODER SIGNATURES DEBUG FAIL]'not in seen,seen[-6000:];verify()
for e in j['entries']:
 for name in e['exports']:assert 'VERIFIED] '+name in seen,name
pid=int((b/'decoder-hypotheses-server.pid').read_text());status=Path('/proc/'+str(pid)+'/status').read_text();units=Path('/tmp/hol-decoder-hypotheses-baseline-units.txt').read_text().split();assert set(j['baseline_units'])|{e['unit']for e in j['entries']}<=set(units)
out={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'passed exact-source sealed selected graph dependency warm extension','lineage_limit':j['lineage_limit'],'scope':'Replayed 2 exact sealed units for actual named recursive values and concrete graph hypotheses. Operational services and declaration closure remain open. This adds no new theorems and does not replace final fresh integrated source replay.','parent_pid':pid,'parent_rss_kib':int(status.split('VmRSS:')[1].split()[0]),'elapsed_seconds':elapsed,'peak_rss_kib':peak,'minimum_available_kib':floor,'baseline_units':units,'loaded_additions':[e['unit']for e in j['entries']],'source_receipts':j['entries'],'bootstrap_checkpoint':j['bootstrap_checkpoint'],'bootstrap_checkpoint_sha256':j['bootstrap_checkpoint_sha256'],'preflight_sha256':sha(p),'log':str(target.relative_to(r)),'log_sha256':sha(target),'server_source_sha256':sha(srv),'server_object_sha256':sha(srv.with_suffix('.cmo'))}
(r/'verification/logs/hol-decoder-hypotheses-warm-checkpoint.json').write_text(json.dumps(out,indent=2)+'\n');(r/'verification/logs/hol-decoder-hypotheses-warm-server.ml').write_bytes(srv.read_bytes());print('PASS hypotheses warm parent',pid,'units',len(units),'seconds',elapsed,'peak',peak,flush=True)
