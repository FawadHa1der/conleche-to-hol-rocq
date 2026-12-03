from pathlib import Path
import json,hashlib,re,time,os,signal,datetime,subprocess
r=Path('/work/port');b=Path('/tmp/conleche-field-debug');d=Path('/tmp/conleche-fitted-executed-callee-metadata-debug');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
entries=json.loads(Path('/tmp/hol-fitted-executed-callee-metadata-compiled.json').read_text());boot=r/'verification/logs/hol-decoder-ordinary-warm-checkpoint.json';bootstrap=json.loads(boot.read_text());loaded=set(bootstrap['baseline_units']);exports={};objects=[]
prerequisites=[]
assert Path('/proc/'+str(bootstrap['parent_pid'])+'/status').exists(),'Retained history parent is not live'
assert sha(boot)=='1abb8f0b1d3c96b4a44f593072ae35ba72ac19cbc1231b74206f2f35387485a5'
saved=bootstrap['parent_identity'];proc=Path('/proc')/str(bootstrap['parent_pid']);stat=(proc/'stat').read_text().rsplit(')',1)[1].split()
assert int(stat[19])==saved['start_ticks']
assert (proc/'cmdline').read_bytes().replace(bytes([0]),b' ').decode()==saved['command']
assert sha(r/bootstrap['parent_identity_receipt'])==bootstrap['parent_identity_receipt_sha256']
for ext,key in [('.ml','server_source_sha256'),('.cmo','server_object_sha256'),('.cmi','server_interface_sha256')]:assert sha(Path('/tmp/conleche-decoder-ordinary')/('decoder_ordinary_server'+ext))==bootstrap[key]

for e in entries:
 n=e['unit'];src=r/'hol-light'/(n.lower()+'.ml');obj=d/(n.lower()+'.cmo');assert sha(src)==e['source_sha256'];assert sha(obj)==e['files']['.cmo']['sha256'];assert sha(obj.with_suffix('.cmi'))==e['files']['.cmi']['sha256'];assert n not in loaded
 info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);assert 'Source_nested_prepared_decoder'not in info
 deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(n,set(deps)-loaded)
 exports[n]=re.findall(r'"([A-Z][A-Z0-9_]+)"\s*,\s*\1',src.read_text());assert exports[n];objects.append(str(obj));loaded.add(n)
log=b/'decoder-ordinary-debug.log';offset=log.stat().st_size;seen='';start=time.monotonic();peak=0;floor=1<<50
assert all(not(t/'children').read_text().strip()for t in(proc/'task').iterdir())
assert not(b/'decoder-ordinary-active.pid').exists()
assert int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0])>=2097152,'Prelaunch memory floor'
with(b/'decoder-ordinary-queue').open('w')as f:f.write(' '.join(objects)+'\n')
while True:
 with log.open()as f:f.seek(offset);chunk=f.read();offset=f.tell()
 seen+=chunk
 if '[DECODER ORDINARY DEBUG READY]'in seen:break
 active=b/'decoder-ordinary-active.pid'
 if active.exists():
  try:
   pid=int(active.read_text());rss=int(Path('/proc/'+str(pid)+'/status').read_text().split('VmRSS:')[1].split()[0]);av=int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0]);peak=max(peak,rss);floor=min(floor,av)
   if rss>1048576 or av<2097152 or time.monotonic()-start>90:os.kill(pid,signal.SIGTERM);seen+='\n[FITTED EXECUTED CALLEE RESOURCE STOP] '+json.dumps({'rss_kib':rss,'available_kib':av,'elapsed_seconds':round(time.monotonic()-start,2),'peak_kib':peak,'minimum_available_kib':floor})+'\n';break
  except(FileNotFoundError,ProcessLookupError,IndexError):pass
 time.sleep(.1)
elapsed=round(time.monotonic()-start,2);target=r/'verification/logs/hol-fitted-executed-callee-metadata-target.log';assert not target.exists();target.write_text(seen)
for _ in range(100):
 if all(not(t/'children').read_text().strip()for t in(proc/'task').iterdir()) and not(b/'decoder-ordinary-active.pid').exists():break
 time.sleep(.1)
assert all(not(t/'children').read_text().strip()for t in(proc/'task').iterdir())
assert not(b/'decoder-ordinary-active.pid').exists()
assert int((proc/'stat').read_text().rsplit(')',1)[1].split()[19])==saved['start_ticks']
assert (proc/'cmdline').read_bytes().replace(bytes([0]),b' ').decode()==saved['command']
assert '[DECODER ORDINARY DEBUG PASS]'in seen and '[DECODER ORDINARY DEBUG FAIL]'not in seen,seen[-6000:]
for e in entries:
 n=e['unit'];src=r/'hol-light'/(n.lower()+'.ml');assert sha(src)==e['source_sha256'];assert sha(d/(n.lower()+'.cmo'))==e['files']['.cmo']['sha256'];assert sha(d/(n.lower()+'.cmi'))==e['files']['.cmi']['sha256']
 for th in exports[n]:assert re.search(r'VERIFIED\] '+th+r'\b',seen),th
j={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'Actual generated recursive-call lookup plus accepted source passes and native-safe container records derive the selected class tag, bounds, common openers, and parameter arity. All-fields predecessor and full graph-kit integration remain pending.','exit_code':0,'new_module_count':len(entries),'new_theorem_count':sum(map(len,exports.values())),'module_exports':exports,'theorems':sum(exports.values(),[]),'source_sha256':{'hol-light/'+e['unit'].lower()+'.ml':e['source_sha256']for e in entries},'object_sha256':{e['unit']+'.cmo':e['files']['.cmo']['sha256']for e in entries},'interface_sha256':{e['unit']+'.cmi':e['files']['.cmi']['sha256']for e in entries},'log':'logs/'+target.name,'kernel_log_sha256':sha(target),'elapsed_seconds':elapsed,'peak_kib':peak,'minimum_available_kib':floor,'bootstrap_checkpoint':str(boot.relative_to(r)),'bootstrap_checkpoint_sha256':sha(boot),'runner_registration':'pending','fresh_compilations':entries,'prerequisites':prerequisites}
j['resource_limits']={'timeout_seconds':90,'rss_kib':1048576,'minimum_available_kib':2097152};j['actual_parent_identity']=saved;j['actual_child_exit_verified']=True;j['helper_source']=str(Path(__file__).relative_to(r));j['helper_source_sha256']=sha(Path(__file__))
receipt=r/'verification/logs/hol-fitted-executed-callee-metadata-checkpoint.json';assert not receipt.exists();receipt.write_text(json.dumps(j,indent=2)+'\n');print('PASS fitted executed callee',len(entries),'modules',sum(map(len,exports.values())),'exports',elapsed,'seconds',peak,'KiB',flush=True)
