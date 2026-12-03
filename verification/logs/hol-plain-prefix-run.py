from pathlib import Path
import json,hashlib,re,time,os,signal,datetime,subprocess
r=Path('/work/port');b=Path('/tmp/conleche-field-debug');d=Path('/tmp/conleche-plain-prefix-debug');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
entries=json.loads(Path('/tmp/hol-plain-prefix-compiled.json').read_text());boot=r/'verification/logs/hol-decoder-eta2-warm-checkpoint.json';bootstrap=json.loads(boot.read_text());loaded=set(bootstrap['baseline_units']);exports={};objects=[]
prerequisites=[]
pp=r/'verification/logs/hol-own-root-comparison-checkpoint.json';pj=json.loads(pp.read_text());pn='Source_generated_own_parameter_prefix';pd=b
assert pj['status']=='target_kernel_passed_full_audit_pending' and sha(r/pj['target_log'])==pj['target_log_sha256']
own_units=[]
def load_own(unit):
 if unit in loaded:return
 hashes=pj['target_objects'][unit]
 for ext in ['.ml','.cmo','.cmi']:assert sha(pd/(unit.lower()+ext))==hashes[ext]
 assert sha(r/'hol-light'/(unit.lower()+'.ml'))==hashes['.ml']
 if unit in pj['dependency_receipts']:
  dep=pj['dependency_receipts'][unit];cp=r/dep['checkpoint'];assert sha(cp)==dep['checkpoint_sha256']
  for ext,h in dep['objects'].items():assert hashes[ext]==h
 info=subprocess.check_output(['ocamlobjinfo',str(pd/(unit.lower()+'.cmo'))],text=True);deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split()
 for dep in deps:
  if dep not in loaded:load_own(dep)
 objects.append(str(pd/(unit.lower()+'.cmo')));loaded.add(unit);own_units.append(unit)
load_own(pn)
prerequisites.append({'checkpoint':str(pp.relative_to(r)),'sha256':sha(pp),'units':own_units,'objects':{n:pj['target_objects'][n]for n in own_units}})
pp=r/'verification/logs/hol-nonprop-runtime-checkpoint.json';pj=json.loads(pp.read_text());pn='Source_stored_fire_expected_levels';pd=Path('/tmp/conleche-nonprop-runtime-debug')
assert pj['exit_code']==0 and sha(r/'verification'/pj['log'])==pj['kernel_log_sha256']
assert sha(r/'hol-light'/(pn.lower()+'.ml'))==pj['source_sha256']['hol-light/'+pn.lower()+'.ml']
for ext,key in [('.cmo','object_sha256'),('.cmi','interface_sha256')]:assert sha(pd/(pn.lower()+ext))==pj[key][pn+ext]
info=subprocess.check_output(['ocamlobjinfo',str(pd/(pn.lower()+'.cmo'))],text=True);deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(pn,set(deps)-loaded)
objects.append(str(pd/(pn.lower()+'.cmo')));loaded.add(pn)
prerequisites.append({'checkpoint':str(pp.relative_to(r)),'sha256':sha(pp),'units':[pn]})
for e in entries:
 n=e['unit'];src=r/'hol-light'/(n.lower()+'.ml');obj=d/(n.lower()+'.cmo');assert sha(src)==e['source_sha256'];assert sha(obj)==e['files']['.cmo']['sha256'];assert sha(obj.with_suffix('.cmi'))==e['files']['.cmi']['sha256'];assert n not in loaded
 info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);assert 'Source_nested_prepared_decoder'not in info
 deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(n,set(deps)-loaded)
 exports[n]=re.findall(r'"([A-Z][A-Z0-9_]+)"\s*,\s*\1',src.read_text());assert exports[n];objects.append(str(obj));loaded.add(n)
log=b/'decoder-eta2-debug.log';offset=log.stat().st_size;seen='';start=time.monotonic();peak=0;floor=1<<50
with(b/'decoder-eta2-queue').open('w')as f:f.write(' '.join(objects)+'\n')
while True:
 with log.open()as f:f.seek(offset);chunk=f.read();offset=f.tell()
 seen+=chunk
 if '[DECODER ETA2 DEBUG READY]'in seen:break
 active=b/'decoder-eta2-active.pid'
 if active.exists():
  try:
   pid=int(active.read_text());rss=int(Path('/proc/'+str(pid)+'/status').read_text().split('VmRSS:')[1].split()[0]);av=int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0]);peak=max(peak,rss);floor=min(floor,av)
   if rss>1048576 or av<2097152 or time.monotonic()-start>180:os.kill(pid,signal.SIGTERM);seen+='\n[PLAIN PREFIX RESOURCE STOP] '+json.dumps({'rss_kib':rss,'available_kib':av,'elapsed_seconds':round(time.monotonic()-start,2),'peak_kib':peak,'minimum_available_kib':floor})+'\n';break
  except(FileNotFoundError,ProcessLookupError,IndexError):pass
 time.sleep(.1)
elapsed=round(time.monotonic()-start,2);target=r/'verification/logs/hol-plain-prefix-target.log';target.write_text(seen)
assert '[DECODER ETA2 DEBUG PASS]'in seen and '[DECODER ETA2 DEBUG FAIL]'not in seen,seen[-6000:]
for e in entries:
 n=e['unit'];src=r/'hol-light'/(n.lower()+'.ml');assert sha(src)==e['source_sha256'];assert sha(d/(n.lower()+'.cmo'))==e['files']['.cmo']['sha256'];assert sha(d/(n.lower()+'.cmi'))==e['files']['.cmi']['sha256']
 for th in exports[n]:assert re.search(r'VERIFIED\] '+th+r'\b',seen),th
j={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'The actual own-class generation branch retains the original common parameter variables. Their exact reading under the runtime prefix agrees with the original argument prefix, without requiring a semantic parameter-equality callback.','exit_code':0,'new_module_count':len(entries),'new_theorem_count':sum(map(len,exports.values())),'module_exports':exports,'theorems':sum(exports.values(),[]),'source_sha256':{'hol-light/'+e['unit'].lower()+'.ml':e['source_sha256']for e in entries},'object_sha256':{e['unit']+'.cmo':e['files']['.cmo']['sha256']for e in entries},'interface_sha256':{e['unit']+'.cmi':e['files']['.cmi']['sha256']for e in entries},'log':'logs/'+target.name,'kernel_log_sha256':sha(target),'elapsed_seconds':elapsed,'peak_kib':peak,'minimum_available_kib':floor,'bootstrap_checkpoint':str(boot.relative_to(r)),'bootstrap_checkpoint_sha256':sha(boot),'runner_registration':'pending','fresh_compilations':entries,'prerequisites':prerequisites}
(r/'verification/logs/hol-plain-prefix-checkpoint.json').write_text(json.dumps(j,indent=2)+'\n');print('PASS plain prefix',len(entries),'modules',sum(map(len,exports.values())),'exports',elapsed,'seconds',peak,'KiB',flush=True)
