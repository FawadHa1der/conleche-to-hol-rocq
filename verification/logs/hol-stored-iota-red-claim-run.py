from pathlib import Path
import json,hashlib,re,time,os,signal,datetime,subprocess
r=Path('/work/port');b=Path('/tmp/conleche-field-debug');d=Path('/tmp/conleche-stored-iota-red-claim-debug');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
entries=json.loads(Path('/tmp/hol-stored-iota-red-claim-compiled.json').read_text());boot=r/'verification/logs/hol-decoder-iota-warm-checkpoint.json';bootstrap=json.loads(boot.read_text());loaded=set(bootstrap['baseline_units']);exports={};objects=[]
prerequisites=[]
pp=r/'verification/logs/hol-case3-decoder-checkpoint.json';pj=json.loads(pp.read_text());pd=Path('/tmp/conleche-case3-decoder-debug');names=['Source_fitted_case3_decoder','Source_runtime_case3_decoder']
assert pj['exit_code']==0 and sha(r/'verification'/pj['log'])==pj['kernel_log_sha256']
for pn in names:
 assert sha(r/'hol-light'/(pn.lower()+'.ml'))==pj['source_sha256']['hol-light/'+pn.lower()+'.ml']
 for ext,key in [('.cmo','object_sha256'),('.cmi','interface_sha256')]:assert sha(pd/(pn.lower()+ext))==pj[key][pn+ext]
 info=subprocess.check_output(['ocamlobjinfo',str(pd/(pn.lower()+'.cmo'))],text=True);deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(pn,set(deps)-loaded)
 objects.append(str(pd/(pn.lower()+'.cmo')));loaded.add(pn)
prerequisites.append({'checkpoint':str(pp.relative_to(r)),'sha256':sha(pp),'units':names})
pp=r/'verification/logs/hol-accepted-case3-checkpoint.json';pj=json.loads(pp.read_text());pd=Path('/tmp/conleche-accepted-case3-debug');names=['Source_stored_case3_decoder','Source_selected_case3_iota']
assert pj['exit_code']==0 and sha(r/'verification'/pj['log'])==pj['kernel_log_sha256']
for pn in names:
 assert sha(r/'hol-light'/(pn.lower()+'.ml'))==pj['source_sha256']['hol-light/'+pn.lower()+'.ml']
 for ext,key in [('.cmo','object_sha256'),('.cmi','interface_sha256')]:assert sha(pd/(pn.lower()+ext))==pj[key][pn+ext]
 info=subprocess.check_output(['ocamlobjinfo',str(pd/(pn.lower()+'.cmo'))],text=True);deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(pn,set(deps)-loaded)
 objects.append(str(pd/(pn.lower()+'.cmo')));loaded.add(pn)
prerequisites.append({'checkpoint':str(pp.relative_to(r)),'sha256':sha(pp),'units':names})
for rec,folder,names in [('hol-executed-stored-iota-checkpoint.json','conleche-executed-stored-iota-debug',['Source_prepared_case3_iota','Source_executed_stored_iota']),('hol-accepted-iota-shape-checkpoint.json','conleche-accepted-iota-shape-debug',['Source_runtime_rule_shape','Source_accepted_iota_shape'])]:
 pp=r/'verification/logs'/rec;pj=json.loads(pp.read_text());pd=Path('/tmp')/folder
 assert pj['exit_code']==0 and sha(r/'verification'/pj['log'])==pj['kernel_log_sha256']
 for pn in names:
  assert sha(r/'hol-light'/(pn.lower()+'.ml'))==pj['source_sha256']['hol-light/'+pn.lower()+'.ml']
  for ext,key in [('.cmo','object_sha256'),('.cmi','interface_sha256')]:assert sha(pd/(pn.lower()+ext))==pj[key][pn+ext]
  info=subprocess.check_output(['ocamlobjinfo',str(pd/(pn.lower()+'.cmo'))],text=True);deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(pn,set(deps)-loaded)
  objects.append(str(pd/(pn.lower()+'.cmo')));loaded.add(pn)
 prerequisites.append({'checkpoint':str(pp.relative_to(r)),'sha256':sha(pp),'units':names})
for e in entries:
 n=e['unit'];src=r/'hol-light'/(n.lower()+'.ml');obj=d/(n.lower()+'.cmo');assert sha(src)==e['source_sha256'];assert sha(obj)==e['files']['.cmo']['sha256'];assert sha(obj.with_suffix('.cmi'))==e['files']['.cmi']['sha256'];assert n not in loaded
 info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);assert 'Source_nested_prepared_decoder'not in info
 deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(n,set(deps)-loaded)
 exports[n]=re.findall(r'"([A-Z][A-Z0-9_]+)"\s*,\s*\1',src.read_text());assert exports[n];objects.append(str(obj));loaded.add(n)
log=b/'decoder-iota-debug.log';offset=log.stat().st_size;seen='';start=time.monotonic();peak=0;floor=1<<50
with(b/'decoder-iota-queue').open('w')as f:f.write(' '.join(objects)+'\n')
while True:
 with log.open()as f:f.seek(offset);chunk=f.read();offset=f.tell()
 seen+=chunk
 if '[DECODER IOTA DEBUG READY]'in seen:break
 active=b/'decoder-iota-active.pid'
 if active.exists():
  try:
   pid=int(active.read_text());rss=int(Path('/proc/'+str(pid)+'/status').read_text().split('VmRSS:')[1].split()[0]);av=int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0]);peak=max(peak,rss);floor=min(floor,av)
   if rss>1048576 or av<2097152 or time.monotonic()-start>180:os.kill(pid,signal.SIGTERM);seen+='\n[STORED IOTA RED CLAIM RESOURCE STOP] '+json.dumps({'rss_kib':rss,'available_kib':av,'elapsed_seconds':round(time.monotonic()-start,2),'peak_kib':peak,'minimum_available_kib':floor})+'\n';break
  except(FileNotFoundError,ProcessLookupError,IndexError):pass
 time.sleep(.1)
elapsed=round(time.monotonic()-start,2);target=r/'verification/logs/hol-stored-iota-red-claim-target.log';target.write_text(seen)
assert '[DECODER IOTA DEBUG PASS]'in seen and '[DECODER IOTA DEBUG FAIL]'not in seen,seen[-6000:]
for e in entries:
 n=e['unit'];src=r/'hol-light'/(n.lower()+'.ml');assert sha(src)==e['source_sha256'];assert sha(d/(n.lower()+'.cmo'))==e['files']['.cmo']['sha256'];assert sha(d/(n.lower()+'.cmi'))==e['files']['.cmi']['sha256']
 for th in exports[n]:assert re.search(r'VERIFIED\] '+th+r'\b',seen),th
j={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'Actual successful stored recursor execution satisfies the full source_redClaim service contract, including scope, annotated-leaf provenance, graded output and equality for every admissible runtime context. Runtime accepted history derives structural scope; generated graph metadata supplies semantic computation. Prior builtin/construction state, static coverage, fitted graph kit and lower-fuel service induction remain explicit. The semantic transport of historical recursors to later environments and final declaration/service closure remain open.','exit_code':0,'new_module_count':len(entries),'new_theorem_count':sum(map(len,exports.values())),'module_exports':exports,'theorems':sum(exports.values(),[]),'source_sha256':{'hol-light/'+e['unit'].lower()+'.ml':e['source_sha256']for e in entries},'object_sha256':{e['unit']+'.cmo':e['files']['.cmo']['sha256']for e in entries},'interface_sha256':{e['unit']+'.cmi':e['files']['.cmi']['sha256']for e in entries},'log':'logs/'+target.name,'kernel_log_sha256':sha(target),'elapsed_seconds':elapsed,'peak_kib':peak,'minimum_available_kib':floor,'bootstrap_checkpoint':str(boot.relative_to(r)),'bootstrap_checkpoint_sha256':sha(boot),'runner_registration':'pending','fresh_compilations':entries,'prerequisites':prerequisites}
(r/'verification/logs/hol-stored-iota-red-claim-checkpoint.json').write_text(json.dumps(j,indent=2)+'\n');print('PASS stored iota red claim',len(entries),'modules',sum(map(len,exports.values())),'exports',elapsed,'seconds',peak,'KiB',flush=True)
