from pathlib import Path
import json,hashlib,re,time,os,signal,datetime,subprocess
r=Path('/work/port');b=Path('/tmp/conleche-field-debug');d=Path('/tmp/conleche-eta-builders-debug');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
entries=json.loads(Path('/tmp/hol-eta-builders-compiled.json').read_text());boot=r/'verification/logs/hol-decoder-clean-resume-checkpoint.json';bootstrap=json.loads(boot.read_text());loaded=set(bootstrap['baseline_units']);exports={};objects=[]
for e in entries:
 n=e['unit'];src=r/'hol-light'/(n.lower()+'.ml');obj=d/(n.lower()+'.cmo');assert sha(src)==e['source_sha256'];assert sha(obj)==e['files']['.cmo']['sha256'];assert n not in loaded
 info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);assert 'Source_nested_prepared_decoder'not in info
 deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(n,set(deps)-loaded)
 exports[n]=re.findall(r'"([A-Z][A-Z0-9_]+)"\s*,\s*\1',src.read_text());assert exports[n];objects.append(str(obj));loaded.add(n)
log=b/'decoder-resume-debug.log';offset=log.stat().st_size;seen='';start=time.monotonic();peak=0;floor=1<<50
with(b/'decoder-resume-queue').open('w')as f:f.write(' '.join(objects)+'\n')
while True:
 with log.open()as f:f.seek(offset);chunk=f.read();offset=f.tell()
 seen+=chunk
 if '[DECODER RESUME DEBUG READY]'in seen:break
 active=b/'decoder-resume-active.pid'
 if active.exists():
  try:
   pid=int(active.read_text());rss=int(Path('/proc/'+str(pid)+'/status').read_text().split('VmRSS:')[1].split()[0]);av=int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0]);peak=max(peak,rss);floor=min(floor,av)
   if rss>1048576 or av<2097152 or time.monotonic()-start>180:os.kill(pid,signal.SIGTERM);seen+='\n[ETA BUILDERS RESOURCE STOP]\n';break
  except(FileNotFoundError,ProcessLookupError,IndexError):pass
 time.sleep(.1)
elapsed=round(time.monotonic()-start,2);target=r/'verification/logs/hol-eta-builders-target.log';target.write_text(seen)
assert '[DECODER RESUME DEBUG PASS]'in seen and '[DECODER RESUME DEBUG FAIL]'not in seen,seen[-6000:]
for e in entries:
 n=e['unit'];src=r/'hol-light'/(n.lower()+'.ml');assert sha(src)==e['source_sha256'];assert sha(d/(n.lower()+'.cmo'))==e['files']['.cmo']['sha256']
 for th in exports[n]:assert re.search(r'VERIFIED\] '+th+r'\b',seen),th
j={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'Singleton-fibre membership and a nonpoint major determine typed projected fields and exact constructor reconstruction. Actual accepted nonrecursive singleton carriers instantiate this builder without supplying candidate field fits. Any fitted literal dependent telescope gives teleFit and, with checked graded type membership, application slots. A recorded singleton normalized constructor obtains both those slots and exact major reconstruction using constructor membership derived from its normalized type. A fitted raw parameter telescope and named constructor type membership extend those field slots to the full named application. Source eta metadata, actual accepted prefix instantiation and unrestricted major preparation are not yet closed.','exit_code':0,'new_module_count':len(entries),'new_theorem_count':sum(map(len,exports.values())),'module_exports':exports,'theorems':sum(exports.values(),[]),'source_sha256':{'hol-light/'+e['unit'].lower()+'.ml':e['source_sha256']for e in entries},'object_sha256':{e['unit']+'.cmo':e['files']['.cmo']['sha256']for e in entries},'interface_sha256':{e['unit']+'.cmi':e['files']['.cmi']['sha256']for e in entries},'log':'logs/'+target.name,'kernel_log_sha256':sha(target),'elapsed_seconds':elapsed,'peak_kib':peak,'minimum_available_kib':floor,'bootstrap_checkpoint':str(boot.relative_to(r)),'bootstrap_checkpoint_sha256':sha(boot),'runner_registration':'pending','fresh_compilations':entries}
(r/'verification/logs/hol-eta-builders-checkpoint.json').write_text(json.dumps(j,indent=2)+'\n');print('PASS eta builders',len(entries),'modules',sum(map(len,exports.values())),'exports',elapsed,'seconds',peak,'KiB',flush=True)
