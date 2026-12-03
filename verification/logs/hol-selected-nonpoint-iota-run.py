from pathlib import Path
import json,hashlib,re,time,os,signal,datetime,subprocess
r=Path('/work/port');b=Path('/tmp/conleche-field-debug');d=Path('/tmp/conleche-selected-nonpoint-iota-debug');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
entries=json.loads(Path('/tmp/hol-selected-nonpoint-iota-compiled.json').read_text());boot=r/'verification/logs/hol-decoder-eta2-warm-checkpoint.json';bootstrap=json.loads(boot.read_text());loaded=set(bootstrap['baseline_units']);exports={};objects=[]
prerequisites=[]
for rec,folder,names in [('hol-prepared-nonpoint-ready-checkpoint.json','conleche-prepared-nonpoint-ready-debug',['Source_prepared_nonpoint_ready']),('hol-nonpoint-injection-decoder-checkpoint.json','conleche-nonpoint-injection-decoder-debug',['Source_nonpoint_injection_decoder'])]:
 pp=r/'verification/logs'/rec;pj=json.loads(pp.read_text());pd=Path('/tmp')/folder
 assert pj['exit_code']==0 and sha(r/'verification'/pj['log'])==pj['kernel_log_sha256']
 for pn in names:
  assert sha(r/'hol-light'/(pn.lower()+'.ml'))==pj['source_sha256']['hol-light/'+pn.lower()+'.ml']
  for ext,key in [('.cmo','object_sha256'),('.cmi','interface_sha256')]:assert sha(pd/(pn.lower()+ext))==pj[key][pn+ext]
  objects.append(str(pd/(pn.lower()+'.cmo')));loaded.add(pn)
 prerequisites.append({'checkpoint':str(pp.relative_to(r)),'sha256':sha(pp),'units':names})
legacy_path=r/'verification/logs/executed-constructor-computation-checkpoint.json'
legacy=json.loads(legacy_path.read_text());assert legacy['exit_code']==0 and sha(r/'verification'/legacy['log'])==legacy['kernel_log_sha256']
legacy_prerequisites=[]
for pn in legacy['runtime_order']:
 if pn in loaded:continue
 src=r/'hol-light'/(pn.lower()+'.ml');obj=b/(pn.lower()+'.cmo');cmi=obj.with_suffix('.cmi')
 assert sha(src)==legacy['runtime_source_sha256']['hol-light/'+src.name]
 assert sha(obj)==legacy['runtime_object_sha256'][pn+'.cmo']
 info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);assert 'Source_nested_prepared_decoder'not in info
 deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(pn,set(deps)-loaded)
 legacy_prerequisites.append({'unit':pn,'source_sha256':sha(src),'object_sha256':sha(obj),'interface_sha256':sha(cmi),'objinfo':info})
 objects.append(str(obj));loaded.add(pn)
prerequisites.append({'checkpoint':str(legacy_path.relative_to(r)),'sha256':sha(legacy_path),'units':[x['unit']for x in legacy_prerequisites]})
pp=r/'verification/logs/hol-prepared-nonpoint-decoder-checkpoint.json';pj=json.loads(pp.read_text());pd=Path('/tmp/conleche-prepared-nonpoint-decoder-debug');pn='Source_prepared_nonpoint_decoder'
assert pj['exit_code']==0 and sha(r/'verification'/pj['log'])==pj['kernel_log_sha256']
assert sha(r/'hol-light'/(pn.lower()+'.ml'))==pj['source_sha256']['hol-light/'+pn.lower()+'.ml']
for ext,key in [('.cmo','object_sha256'),('.cmi','interface_sha256')]:assert sha(pd/(pn.lower()+ext))==pj[key][pn+ext]
objects.append(str(pd/(pn.lower()+'.cmo')));loaded.add(pn)
prerequisites.append({'checkpoint':str(pp.relative_to(r)),'sha256':sha(pp),'units':[pn]})
pp=r/'verification/logs/hol-stored-nonpoint-decoder-checkpoint.json';pj=json.loads(pp.read_text());pd=Path('/tmp/conleche-stored-nonpoint-decoder-debug');pn='Source_stored_nonpoint_decoder'
assert pj['exit_code']==0 and sha(r/'verification'/pj['log'])==pj['kernel_log_sha256']
assert sha(r/'hol-light'/(pn.lower()+'.ml'))==pj['source_sha256']['hol-light/'+pn.lower()+'.ml']
for ext,key in [('.cmo','object_sha256'),('.cmi','interface_sha256')]:assert sha(pd/(pn.lower()+ext))==pj[key][pn+ext]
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
   if rss>1048576 or av<2097152 or time.monotonic()-start>180:os.kill(pid,signal.SIGTERM);seen+='\n[SELECTED NONPOINT IOTA RESOURCE STOP] '+json.dumps({'rss_kib':rss,'available_kib':av,'elapsed_seconds':round(time.monotonic()-start,2),'peak_kib':peak,'minimum_available_kib':floor})+'\n';break
  except(FileNotFoundError,ProcessLookupError,IndexError):pass
 time.sleep(.1)
elapsed=round(time.monotonic()-start,2);target=r/'verification/logs/hol-selected-nonpoint-iota-target.log';target.write_text(seen)
assert '[DECODER ETA2 DEBUG PASS]'in seen and '[DECODER ETA2 DEBUG FAIL]'not in seen,seen[-6000:]
for e in entries:
 n=e['unit'];src=r/'hol-light'/(n.lower()+'.ml');assert sha(src)==e['source_sha256'];assert sha(d/(n.lower()+'.cmo'))==e['files']['.cmo']['sha256'];assert sha(d/(n.lower()+'.cmi'))==e['files']['.cmi']['sha256']
 for th in exports[n]:assert re.search(r'VERIFIED\] '+th+r'\b',seen),th
for item in legacy_prerequisites:
 pn=item['unit'];assert sha(r/'hol-light'/(pn.lower()+'.ml'))==item['source_sha256']
 assert sha(b/(pn.lower()+'.cmo'))==item['object_sha256'];assert sha(b/(pn.lower()+'.cmi'))==item['interface_sha256']
j={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'The actual selected rule result has the same reading as the original accepted recursor application when its major is nonpoint. Metadata, decoder and field fits derive from the actual run; preparation supplies argument readiness without a case-3 or fire-check premise. Preparation reduction, prior builtin state/static coverage and fitted graph kit remain explicit.','exit_code':0,'new_module_count':len(entries),'new_theorem_count':sum(map(len,exports.values())),'module_exports':exports,'theorems':sum(exports.values(),[]),'source_sha256':{'hol-light/'+e['unit'].lower()+'.ml':e['source_sha256']for e in entries},'object_sha256':{e['unit']+'.cmo':e['files']['.cmo']['sha256']for e in entries},'interface_sha256':{e['unit']+'.cmi':e['files']['.cmi']['sha256']for e in entries},'log':'logs/'+target.name,'kernel_log_sha256':sha(target),'elapsed_seconds':elapsed,'peak_kib':peak,'minimum_available_kib':floor,'bootstrap_checkpoint':str(boot.relative_to(r)),'bootstrap_checkpoint_sha256':sha(boot),'runner_registration':'pending','fresh_compilations':entries,'prerequisites':prerequisites,'retained_sealed_prerequisites':legacy_prerequisites,'retained_interface_note':'Retained nonpoint computation source/object pairs match the sealed 2026-11-21 receipt. Current interfaces are hash-recorded and checked through original-name dynamic replay; final all-source rebuild remains required.'}
(r/'verification/logs/hol-selected-nonpoint-iota-checkpoint.json').write_text(json.dumps(j,indent=2)+'\n');print('PASS selected nonpoint iota',len(entries),'modules',sum(map(len,exports.values())),'exports',elapsed,'seconds',peak,'KiB',flush=True)
