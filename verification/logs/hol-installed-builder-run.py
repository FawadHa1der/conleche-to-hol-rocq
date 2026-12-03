from pathlib import Path
import json,hashlib,re,time,os,signal,datetime,subprocess
r=Path('/work/port');b=Path('/tmp/conleche-field-debug');d=Path('/tmp/conleche-installed-builder-debug');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
entries=json.loads(Path('/tmp/hol-installed-builder-compiled.json').read_text());boot=r/'verification/logs/hol-decoder-eta-warm-checkpoint.json';bootstrap=json.loads(boot.read_text());loaded=set(bootstrap['baseline_units']);exports={};objects=[]
prereq=r/'verification/logs/hol-named-builder-checkpoint.json';pj=json.loads(prereq.read_text());pn='Source_accepted_named_builder';pd=Path('/tmp/conleche-named-builder-debug')
assert sha(r/'hol-light/source_accepted_named_builder.ml')==pj['source_sha256']['hol-light/source_accepted_named_builder.ml']
for ext,key in [('.cmo','object_sha256'),('.cmi','interface_sha256')]:assert sha(pd/(pn.lower()+ext))==pj[key][pn+ext]
objects.append(str(pd/(pn.lower()+'.cmo')));loaded.add(pn)
for e in entries:
 n=e['unit'];src=r/'hol-light'/(n.lower()+'.ml');obj=d/(n.lower()+'.cmo');assert sha(src)==e['source_sha256'];assert sha(obj)==e['files']['.cmo']['sha256'];assert n not in loaded
 info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);assert 'Source_nested_prepared_decoder'not in info
 deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(n,set(deps)-loaded)
 exports[n]=re.findall(r'"([A-Z][A-Z0-9_]+)"\s*,\s*\1',src.read_text());assert exports[n];objects.append(str(obj));loaded.add(n)
log=b/'decoder-eta-debug.log';offset=log.stat().st_size;seen='';start=time.monotonic();peak=0;floor=1<<50
with(b/'decoder-eta-queue').open('w')as f:f.write(' '.join(objects)+'\n')
while True:
 with log.open()as f:f.seek(offset);chunk=f.read();offset=f.tell()
 seen+=chunk
 if '[DECODER ETA DEBUG READY]'in seen:break
 active=b/'decoder-eta-active.pid'
 if active.exists():
  try:
   pid=int(active.read_text());rss=int(Path('/proc/'+str(pid)+'/status').read_text().split('VmRSS:')[1].split()[0]);av=int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0]);peak=max(peak,rss);floor=min(floor,av)
   if rss>1048576 or av<2097152 or time.monotonic()-start>180:os.kill(pid,signal.SIGTERM);seen+='\n[INSTALLED BUILDER RESOURCE STOP]\n';break
  except(FileNotFoundError,ProcessLookupError,IndexError):pass
 time.sleep(.1)
elapsed=round(time.monotonic()-start,2);target=r/'verification/logs/hol-installed-builder-target.log';target.write_text(seen)
assert '[DECODER ETA DEBUG PASS]'in seen and '[DECODER ETA DEBUG FAIL]'not in seen,seen[-6000:]
for e in entries:
 n=e['unit'];src=r/'hol-light'/(n.lower()+'.ml');assert sha(src)==e['source_sha256'];assert sha(d/(n.lower()+'.cmo'))==e['files']['.cmo']['sha256']
 for th in exports[n]:assert re.search(r'VERIFIED\] '+th+r'\b',seen),th
j={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'Actual accepted eta metadata and retained installed runtime heads derive constructor slots and exact reconstruction from typed former application membership. The first-parameter fit, singleton carrier membership, constructor typing and all fabricated constructor slots are derived. Prior builtinState and former application slots/type membership remain explicit; source eta preparation and general service closure remain open.','exit_code':0,'new_module_count':len(entries),'new_theorem_count':sum(map(len,exports.values())),'module_exports':exports,'theorems':sum(exports.values(),[]),'source_sha256':{'hol-light/'+e['unit'].lower()+'.ml':e['source_sha256']for e in entries},'object_sha256':{e['unit']+'.cmo':e['files']['.cmo']['sha256']for e in entries},'interface_sha256':{e['unit']+'.cmi':e['files']['.cmi']['sha256']for e in entries},'log':'logs/'+target.name,'kernel_log_sha256':sha(target),'elapsed_seconds':elapsed,'peak_kib':peak,'minimum_available_kib':floor,'bootstrap_checkpoint':str(boot.relative_to(r)),'bootstrap_checkpoint_sha256':sha(boot),'runner_registration':'pending','fresh_compilations':entries,'prerequisite_checkpoint':str(prereq.relative_to(r)),'prerequisite_checkpoint_sha256':sha(prereq)}
(r/'verification/logs/hol-installed-builder-checkpoint.json').write_text(json.dumps(j,indent=2)+'\n');print('PASS installed builder',len(entries),'modules',sum(map(len,exports.values())),'exports',elapsed,'seconds',peak,'KiB',flush=True)
