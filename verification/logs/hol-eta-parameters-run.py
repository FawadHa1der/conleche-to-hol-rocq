from pathlib import Path
import json,hashlib,re,time,os,signal,datetime,subprocess
r=Path('/work/port');b=Path('/tmp/conleche-field-debug');d=Path('/tmp/conleche-eta-parameters-debug');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
entries=json.loads(Path('/tmp/hol-eta-parameters-compiled.json').read_text());boot=r/'verification/logs/hol-decoder-clean-resume-checkpoint.json';bootstrap=json.loads(boot.read_text());loaded=set(bootstrap['baseline_units']);exports={};objects=[]
sealed=r/'verification/logs/hol-eta-builders-checkpoint.json';proof=json.loads(sealed.read_text());reused={}
for n in ['Source_single_fibre_builder','Source_fitted_telescope_slots']:
 src=r/'hol-light'/(n.lower()+'.ml');obj=Path('/tmp/conleche-eta-builders-debug')/(n.lower()+'.cmo');assert sha(src)==proof['source_sha256']['hol-light/'+src.name];assert sha(obj)==proof['object_sha256'][n+'.cmo'];assert sha(obj.with_suffix('.cmi'))==proof['interface_sha256'][n+'.cmi'];assert n not in loaded
 info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(n,set(deps)-loaded)
 objects.append(str(obj));loaded.add(n);reused[n]={'source_sha256':sha(src),'object_sha256':sha(obj),'interface_sha256':sha(obj.with_suffix('.cmi')),'checkpoint':str(sealed.relative_to(r)),'checkpoint_sha256':sha(sealed)}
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
   if rss>1048576 or av<2097152 or time.monotonic()-start>180:os.kill(pid,signal.SIGTERM);seen+='\n[ETA PARAMETERS RESOURCE STOP]\n';break
  except(FileNotFoundError,ProcessLookupError,IndexError):pass
 time.sleep(.1)
elapsed=round(time.monotonic()-start,2);target=r/'verification/logs/hol-eta-parameters-target.log';target.write_text(seen)
assert '[DECODER RESUME DEBUG PASS]'in seen and '[DECODER RESUME DEBUG FAIL]'not in seen,seen[-6000:]
for e in entries:
 n=e['unit'];src=r/'hol-light'/(n.lower()+'.ml');assert sha(src)==e['source_sha256'];assert sha(d/(n.lower()+'.cmo'))==e['files']['.cmo']['sha256']
 for th in exports[n]:assert re.search(r'VERIFIED\] '+th+r'\b',seen),th
j={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'The actual accepted constructor parameter comparison gives equivalence between its fitted raw parameter vector and the prior first former\'s fitted vector. This includes the reverse direction needed by eta fabrication. A second theorem obtains normalized singleton constructor slots and exact reconstruction from the actual return-value support produced by normalization. Prior builtinState and successful accepted nonrecursive block stages remain explicit; full eta preparation and declaration/service closure remain open.','exit_code':0,'new_module_count':len(entries),'new_theorem_count':sum(map(len,exports.values())),'module_exports':exports,'theorems':sum(exports.values(),[]),'source_sha256':{'hol-light/'+e['unit'].lower()+'.ml':e['source_sha256']for e in entries},'object_sha256':{e['unit']+'.cmo':e['files']['.cmo']['sha256']for e in entries},'interface_sha256':{e['unit']+'.cmi':e['files']['.cmi']['sha256']for e in entries},'log':'logs/'+target.name,'kernel_log_sha256':sha(target),'elapsed_seconds':elapsed,'peak_kib':peak,'minimum_available_kib':floor,'bootstrap_checkpoint':str(boot.relative_to(r)),'bootstrap_checkpoint_sha256':sha(boot),'runner_registration':'pending','fresh_compilations':entries,'reused_checked_dependencies':reused}
(r/'verification/logs/hol-eta-parameters-checkpoint.json').write_text(json.dumps(j,indent=2)+'\n');print('PASS eta parameters',len(entries),'modules',sum(map(len,exports.values())),'exports',elapsed,'seconds',peak,'KiB',flush=True)
