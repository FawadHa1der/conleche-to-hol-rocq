from pathlib import Path
import json,hashlib,re,time,os,signal,datetime,subprocess
r=Path('/work/port');b=Path('/tmp/conleche-field-debug');d=Path('/tmp/conleche-prepared-nested-iota-debug');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
entries=json.loads(Path('/tmp/hol-prepared-nested-iota-compiled.json').read_text());boot=r/'verification/logs/hol-decoder-eta2-warm-checkpoint.json';bootstrap=json.loads(boot.read_text());loaded=set(bootstrap['baseline_units']);exports={};objects=[]
prerequisites=[]
for rec,folder,names in [('hol-eta-build-family-checkpoint.json','conleche-eta-build-family-debug',['Source_eta_build_family','Source_accepted_eta_build_family']),('hol-eta-execution-checkpoint.json','conleche-eta-execution-debug',['Source_major_eta_execution']),('hol-eta-build-sound-checkpoint.json','conleche-eta-build-sound-debug',['Source_eta_build_fabrication','Source_eta_build_fabrication_red','Source_major_eta_build_sound']),('hol-major-dispatch-checkpoint.json','conleche-major-dispatch-debug',['Source_major_eta_guards','Source_major_noneta_execution','Source_major_noneta_typed_sound','Source_major_conversion_execution']),('hol-prepare-construction-checkpoint.json','conleche-prepare-construction-debug',['Source_major_construction_sound','Source_prepare_construction_sound']),('hol-eta-build-preservation-checkpoint.json','conleche-eta-build-preservation-debug',['Source_rec_eta_build'])]:
 pp=r/'verification/logs'/rec;pj=json.loads(pp.read_text());pd=Path('/tmp')/folder
 assert pj['exit_code']==0 and sha(r/'verification'/pj['log'])==pj['kernel_log_sha256']
 for pn in names:
  assert sha(r/'hol-light'/(pn.lower()+'.ml'))==pj['source_sha256']['hol-light/'+pn.lower()+'.ml']
  for ext,key in [('.cmo','object_sha256'),('.cmi','interface_sha256')]:assert sha(pd/(pn.lower()+ext))==pj[key][pn+ext]
  objects.append(str(pd/(pn.lower()+'.cmo')));loaded.add(pn)
 prerequisites.append({'checkpoint':str(pp.relative_to(r)),'sha256':sha(pp),'units':names})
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
   if rss>1048576 or av<2097152 or time.monotonic()-start>180:os.kill(pid,signal.SIGTERM);seen+='\n[PREPARED NESTED IOTA RESOURCE STOP]\n';break
  except(FileNotFoundError,ProcessLookupError,IndexError):pass
 time.sleep(.1)
elapsed=round(time.monotonic()-start,2);target=r/'verification/logs/hol-prepared-nested-iota-target.log';target.write_text(seen)
assert '[DECODER ETA2 DEBUG PASS]'in seen and '[DECODER ETA2 DEBUG FAIL]'not in seen,seen[-6000:]
for e in entries:
 n=e['unit'];src=r/'hol-light'/(n.lower()+'.ml');assert sha(src)==e['source_sha256'];assert sha(d/(n.lower()+'.cmo'))==e['files']['.cmo']['sha256'];assert sha(d/(n.lower()+'.cmi'))==e['files']['.cmi']['sha256']
 for th in exports[n]:assert re.search(r'VERIFIED\] '+th+r'\b',seen),th
j={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'The actual selected nested iota execution derives preparation soundness for all K/eta/And branches, then proves the returned syntax graded and equal to the original recursor graph call. Accepted generator storage derives the graded output model, exact eta guards and preserved construction invariant from the input model. Still explicit are inherited construction and builtin state, smaller-fuel callback soundness, fitted graph-kit law, exact nested case metadata and structural coverage. Other iota cases, full semantic/service induction and final integrated original-name replay remain open.','exit_code':0,'new_module_count':len(entries),'new_theorem_count':sum(map(len,exports.values())),'module_exports':exports,'theorems':sum(exports.values(),[]),'source_sha256':{'hol-light/'+e['unit'].lower()+'.ml':e['source_sha256']for e in entries},'object_sha256':{e['unit']+'.cmo':e['files']['.cmo']['sha256']for e in entries},'interface_sha256':{e['unit']+'.cmi':e['files']['.cmi']['sha256']for e in entries},'log':'logs/'+target.name,'kernel_log_sha256':sha(target),'elapsed_seconds':elapsed,'peak_kib':peak,'minimum_available_kib':floor,'bootstrap_checkpoint':str(boot.relative_to(r)),'bootstrap_checkpoint_sha256':sha(boot),'runner_registration':'pending','fresh_compilations':entries,'prerequisites':prerequisites}
(r/'verification/logs/hol-prepared-nested-iota-checkpoint.json').write_text(json.dumps(j,indent=2)+'\n');print('PASS prepared nested iota',len(entries),'modules',sum(map(len,exports.values())),'exports',elapsed,'seconds',peak,'KiB',flush=True)
