from pathlib import Path
import json,hashlib,re,time,os,signal,datetime
r=Path('/work/port');b=Path('/tmp/conleche-field-debug');c=Path('/tmp/conleche-decoder-clean-resume');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();unit='Source_selected_nested_iota';src=r/'hol-light'/(unit.lower()+'.ml');obj=c/(unit.lower()+'.cmo');compiled=json.loads(Path('/tmp/hol-decoder-clean-compiled.json').read_text());entry=next(x for x in compiled if x['unit']==unit);assert sha(src)==entry['source_sha256'];assert sha(obj)==entry['files']['.cmo']['sha256'];boot=r/'verification/logs/hol-decoder-clean-resume-checkpoint.json';bootstrap=json.loads(boot.read_text());assert unit not in bootstrap['baseline_units'];assert Path('/proc/'+str(bootstrap['parent_pid'])+'/status').exists()
log=b/'decoder-resume-debug.log';offset=log.stat().st_size;seen='';peak=0;start=time.monotonic()
with(b/'decoder-resume-queue').open('w')as f:f.write(str(obj)+'\n')
while True:
 with log.open()as f:f.seek(offset);new=f.read();offset=f.tell()
 seen+=new
 if '[DECODER RESUME DEBUG READY]'in seen:break
 active=b/'decoder-resume-active.pid'
 if active.exists():
  try:
   pid=int(active.read_text());rss=int(Path('/proc/'+str(pid)+'/status').read_text().split('VmRSS:')[1].split()[0]);av=int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0]);peak=max(peak,rss)
   if rss>1048576 or av<2097152 or time.monotonic()-start>90:os.kill(pid,signal.SIGTERM);seen+='\n[SELECTED NESTED RESOURCE STOP]\n';break
  except(FileNotFoundError,ProcessLookupError,IndexError):pass
 time.sleep(.1)
elapsed=round(time.monotonic()-start,2);target=r/'verification/logs/hol-selected-nested-iota-target.log';target.write_text(seen)
assert '[DECODER RESUME DEBUG PASS]'in seen and '[DECODER RESUME DEBUG FAIL]'not in seen,seen[-6000:]
assert sha(src)==entry['source_sha256'];assert sha(obj)==entry['files']['.cmo']['sha256'];exports=re.findall(r'"([A-Z][A-Z0-9_]+)"\s*,\s*\1',src.read_text());assert exports==['SOURCE_SELECTED_NESTED_IOTA_EQUAL'];assert all('[SOURCE SELECTED NESTED IOTA VERIFIED] '+x in seen for x in exports)
j={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'The exact successfully executed selected nested case3 rule yields a graded returned term whose interpretation equals the original graded nonpoint recursor application. Actual source selection, retained decoded major, exact parameter/index fits and generated rule application are composed. Prior source_builtinState, full fitted graph-kit law, lower-fuel callsSound and the preparation redClaim remain explicit. Other iota branches, unrestricted preparation, general declaration/service closure and the final integrated source replay remain open.','exit_code':0,'new_module_count':1,'new_theorem_count':1,'module_exports':{unit:exports},'theorems':exports,'source_sha256':{'hol-light/'+src.name:sha(src)},'object_sha256':{unit+'.cmo':sha(obj)},'interface_sha256':{unit+'.cmi':sha(obj.with_suffix('.cmi'))},'log':'logs/'+target.name,'kernel_log_sha256':sha(target),'elapsed_seconds':elapsed,'peak_kib':peak,'bootstrap_checkpoint':str(boot.relative_to(r)),'bootstrap_checkpoint_sha256':sha(boot),'runner_registration':'pending','bootstrap_lineage_status':'current branch rebuilt under original names with stale draft interface absent; final integrated all-source replay required','fresh_compilation':entry}
(r/'verification/logs/hol-selected-nested-iota-checkpoint.json').write_text(json.dumps(j,indent=2)+'\n');print('PASS selected nested iota',elapsed,peak,'exports',len(exports),flush=True)
