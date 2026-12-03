from pathlib import Path
import json,hashlib,re,time,os,signal,datetime,subprocess
r=Path('/work/port');b=Path('/tmp/conleche-field-debug');d=Path('/tmp/conleche-retained-execution-red-debug');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
entries=json.loads(Path('/tmp/hol-retained-execution-red-compiled.json').read_text());boot=r/'verification/logs/hol-decoder-history-warm-checkpoint.json';bootstrap=json.loads(boot.read_text());loaded=set(bootstrap['baseline_units']);exports={};objects=[]
prerequisites=[]
assert Path('/proc/'+str(bootstrap['parent_pid'])+'/status').exists(),'Retained history parent is not live'
for cohort in ['retained-other-decode', 'retained-other-result']:
 receipt=r/('verification/logs/hol-'+cohort+'-checkpoint.json');pj=json.loads(receipt.read_text());pd=Path('/tmp/conleche-'+cohort+'-debug')
 assert pj['exit_code']==0 and sha(r/'verification'/pj['log'])==pj['kernel_log_sha256']
 for n in pj['module_exports']:
  src=r/'hol-light'/(n.lower()+'.ml');obj=pd/(n.lower()+'.cmo');cmi=obj.with_suffix('.cmi')
  assert sha(src)==pj['source_sha256']['hol-light/'+src.name]
  assert sha(obj)==pj['object_sha256'][n+'.cmo'];assert sha(cmi)==pj['interface_sha256'][n+'.cmi']
  info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);assert 'Source_nested_prepared_decoder'not in info
  deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(n,set(deps)-loaded)
  prerequisites.append({'unit':n,'checkpoint':str(receipt.relative_to(r)),'checkpoint_sha256':sha(receipt),'source_sha256':sha(src),'object_sha256':sha(obj),'interface_sha256':sha(cmi),'object':str(obj)})
  objects.append(str(obj));loaded.add(n)

for e in entries:
 n=e['unit'];src=r/'hol-light'/(n.lower()+'.ml');obj=d/(n.lower()+'.cmo');assert sha(src)==e['source_sha256'];assert sha(obj)==e['files']['.cmo']['sha256'];assert sha(obj.with_suffix('.cmi'))==e['files']['.cmi']['sha256'];assert n not in loaded
 info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);assert 'Source_nested_prepared_decoder'not in info
 deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(n,set(deps)-loaded)
 exports[n]=re.findall(r'"([A-Z][A-Z0-9_]+)"\s*,\s*\1',src.read_text());assert exports[n];objects.append(str(obj));loaded.add(n)
log=b/'decoder-history-debug.log';offset=log.stat().st_size;seen='';start=time.monotonic();peak=0;floor=1<<50
with(b/'decoder-history-queue').open('w')as f:f.write(' '.join(objects)+'\n')
while True:
 with log.open()as f:f.seek(offset);chunk=f.read();offset=f.tell()
 seen+=chunk
 if '[DECODER HISTORY DEBUG READY]'in seen:break
 active=b/'decoder-history-active.pid'
 if active.exists():
  try:
   pid=int(active.read_text());rss=int(Path('/proc/'+str(pid)+'/status').read_text().split('VmRSS:')[1].split()[0]);av=int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0]);peak=max(peak,rss);floor=min(floor,av)
   if rss>1048576 or av<2097152 or time.monotonic()-start>180:os.kill(pid,signal.SIGTERM);seen+='\n[RETAINED EXECUTION RED RESOURCE STOP] '+json.dumps({'rss_kib':rss,'available_kib':av,'elapsed_seconds':round(time.monotonic()-start,2),'peak_kib':peak,'minimum_available_kib':floor})+'\n';break
  except(FileNotFoundError,ProcessLookupError,IndexError):pass
 time.sleep(.1)
elapsed=round(time.monotonic()-start,2);target=r/'verification/logs/hol-retained-execution-red-target.log';target.write_text(seen)
assert '[DECODER HISTORY DEBUG PASS]'in seen and '[DECODER HISTORY DEBUG FAIL]'not in seen,seen[-6000:]
for e in entries:
 n=e['unit'];src=r/'hol-light'/(n.lower()+'.ml');assert sha(src)==e['source_sha256'];assert sha(d/(n.lower()+'.cmo'))==e['files']['.cmo']['sha256'];assert sha(d/(n.lower()+'.cmi'))==e['files']['.cmi']['sha256']
 for th in exports[n]:assert re.search(r'VERIFIED\] '+th+r'\b',seen),th
j={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'Every actual retained stored recursor run satisfies the full source reduction contract in the later environment: original graph computation, result grading, frames and annotated leaves. Actual current declaration history discharges preparation and K guard structure, covering own/nested guarded, K and never-Prop branches. Prior/temporary checker soundness, concrete graph kits and current model/extension/construction invariants still require the final declaration/service induction. This is not end-to-end closure or the mandatory final fresh all-source replay.','exit_code':0,'new_module_count':len(entries),'new_theorem_count':sum(map(len,exports.values())),'module_exports':exports,'theorems':sum(exports.values(),[]),'source_sha256':{'hol-light/'+e['unit'].lower()+'.ml':e['source_sha256']for e in entries},'object_sha256':{e['unit']+'.cmo':e['files']['.cmo']['sha256']for e in entries},'interface_sha256':{e['unit']+'.cmi':e['files']['.cmi']['sha256']for e in entries},'log':'logs/'+target.name,'kernel_log_sha256':sha(target),'elapsed_seconds':elapsed,'peak_kib':peak,'minimum_available_kib':floor,'bootstrap_checkpoint':str(boot.relative_to(r)),'bootstrap_checkpoint_sha256':sha(boot),'runner_registration':'pending','fresh_compilations':entries,'prerequisites':prerequisites}
(r/'verification/logs/hol-retained-execution-red-checkpoint.json').write_text(json.dumps(j,indent=2)+'\n');print('PASS retained execution red',len(entries),'modules',sum(map(len,exports.values())),'exports',elapsed,'seconds',peak,'KiB',flush=True)
