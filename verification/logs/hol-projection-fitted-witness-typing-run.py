from pathlib import Path
import json,hashlib,re,time,os,signal,datetime,subprocess
r=Path('/work/port');b=Path('/tmp/conleche-field-debug');d=Path('/tmp/conleche-projection-fitted-witness-typing-debug');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
entries=json.loads(Path('/tmp/hol-projection-fitted-witness-typing-compiled.json').read_text());boot=r/'verification/logs/hol-decoder-table-types-warm-checkpoint.json';bootstrap=json.loads(boot.read_text());loaded=set(bootstrap['baseline_units']);exports={};objects=[]
prerequisites=[]
assert Path('/proc/'+str(bootstrap['parent_pid'])+'/status').exists(),'Retained history parent is not live'
assert sha(boot)=='b024f495ee0a500aed01244a1bfb5761492b62c847a31b14c5b83e959b4fd592'
saved=bootstrap['parent_identity'];proc=Path('/proc')/str(bootstrap['parent_pid']);stat=(proc/'stat').read_text().rsplit(')',1)[1].split()
assert int(stat[19])==saved['start_ticks']
assert (proc/'cmdline').read_bytes().replace(bytes([0]),b' ').decode()==saved['command']
assert sha(r/bootstrap['parent_identity_receipt'])==bootstrap['parent_identity_receipt_sha256']
for ext,key in [('.ml','server_source_sha256'),('.cmo','server_object_sha256'),('.cmi','server_interface_sha256')]:assert sha(Path('/tmp/conleche-decoder-table-types')/('decoder_table_types_server'+ext))==bootstrap[key]

for cohort in ['eta-available-preparation', 'available-history-services', 'former-history-support','former-history-state','history-former-foundation','history-constructor-01','history-constructor-02','history-constructor-03','positive-container-coverage','container-prior-selection','container-prior-dispatch','container-guarded-cases']:
 receipt=r/('verification/logs/hol-'+cohort+'-checkpoint.json');pj=json.loads(receipt.read_text());pd=Path('/tmp/conleche-'+cohort+'-debug')
 assert pj['exit_code']==0 and sha(r/'verification'/pj['log'])==pj['kernel_log_sha256']
 for n in pj['module_exports']:
  src=r/'hol-light'/(n.lower()+'.ml');obj=pd/(n.lower()+'.cmo');cmi=obj.with_suffix('.cmi')
  assert sha(src)==pj['source_sha256']['hol-light/'+src.name]
  assert sha(obj)==pj['object_sha256'][n+'.cmo'];assert sha(cmi)==pj['interface_sha256'][n+'.cmi']
  info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);assert 'Source_nested_prepared_decoder'not in info
  deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(n,set(deps)-loaded)
  prerequisites.append({'unit':n,'checkpoint':str(receipt.relative_to(r)),'checkpoint_sha256':sha(receipt),'source_sha256':sha(src),'object_sha256':sha(obj),'interface_sha256':sha(cmi),'object':str(obj)})
  
  if n not in loaded:objects.append(str(obj));loaded.add(n)

# Exact sealed Forward source import; no source or prior receipt is rewritten.
for n,cohort in [('Source_positivity_tree','positivity-node-frames'),('Source_positivity_derivation','positivity-node-frames'),('Source_positivity_node_structure','positivity-node-frames'),('Source_positivity_field_leaf','positivity-field-leaf'),('Source_positivity_container_positive','positivity-container-positive'),('Source_positivity_stage_scope','positivity-stage-scope'),('Source_positivity_expansion_scope','positivity-expansion-scope'),('Source_partial_reading','installed-root-readback'),('Source_partial_field_reading','partial-field-reading')]:
 receipt=r/('verification/logs/hol-'+cohort+'-checkpoint.json');pj=json.loads(receipt.read_text());src=r/'hol-light'/(n.lower()+'.ml');obj=b/(n.lower()+'.cmo');cmi=obj.with_suffix('.cmi')
 assert pj['status']=='target_kernel_passed_full_audit_pending'
 assert sha(r/pj['target_log'])==pj['target_log_sha256']
 assert sha(src)==pj['target_objects'][n]['.ml']
 if 'hol-light/'+src.name in pj['source_sha256']:assert sha(src)==pj['source_sha256']['hol-light/'+src.name]
 assert sha(obj)==pj['target_objects'][n]['.cmo'];assert sha(cmi)==pj['target_objects'][n]['.cmi']
 info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);assert 'Source_nested_prepared_decoder'not in info
 deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(n,set(deps)-loaded)
 prerequisites.append({'unit':n,'checkpoint':str(receipt.relative_to(r)),'checkpoint_sha256':sha(receipt),'source_sha256':sha(src),'object_sha256':sha(obj),'interface_sha256':sha(cmi),'object':str(obj)})
 if n not in loaded:objects.append(str(obj));loaded.add(n)

for cohort in ['projection-substitution','projection-telescope-step','projection-body-traversal','projection-parameter-traversal','projection-parameter-frame','projection-telescope','projection-nonpoint-bodies','projection-unused-reading','projection-used-prefix','projection-substitution-chain','projection-generator-prefix','projection-raw-bodies','projection-raw-reading','projection-witness-typing','projection-raw-witness-field']:
 receipt=r/('verification/logs/hol-'+cohort+'-checkpoint.json');pj=json.loads(receipt.read_text());pd=Path('/tmp/conleche-'+cohort+'-debug')
 assert pj['exit_code']==0 and sha(r/'verification'/pj['log'])==pj['kernel_log_sha256']
 for n in pj['module_exports']:
  src=r/'hol-light'/(n.lower()+'.ml');obj=pd/(n.lower()+'.cmo');cmi=obj.with_suffix('.cmi')
  assert sha(src)==pj['source_sha256']['hol-light/'+src.name]
  assert sha(obj)==pj['object_sha256'][n+'.cmo'];assert sha(cmi)==pj['interface_sha256'][n+'.cmi']
  info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);assert 'Source_nested_prepared_decoder'not in info
  deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(n,set(deps)-loaded)
  prerequisites.append({'unit':n,'checkpoint':str(receipt.relative_to(r)),'checkpoint_sha256':sha(receipt),'source_sha256':sha(src),'object_sha256':sha(obj),'interface_sha256':sha(cmi),'object':str(obj)})
  if n not in loaded:objects.append(str(obj));loaded.add(n)

for e in entries:
 n=e['unit'];src=r/'hol-light'/(n.lower()+'.ml');obj=d/(n.lower()+'.cmo');assert sha(src)==e['source_sha256'];assert sha(obj)==e['files']['.cmo']['sha256'];assert sha(obj.with_suffix('.cmi'))==e['files']['.cmi']['sha256'];assert n not in loaded
 info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);assert 'Source_nested_prepared_decoder'not in info
 deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(n,set(deps)-loaded)
 exports[n]=re.findall(r'"([A-Z][A-Z0-9_]+)"\s*,\s*\1',src.read_text());assert exports[n];objects.append(str(obj));loaded.add(n)
# Compare fresh object imports with the exact current sealed warm interfaces.
# Dynlink remains the independent runtime consistency check.
fresh_known_interfaces={}
for known in bootstrap['source_receipts']:
 ci=Path(known['interface']);assert sha(ci)==known['interface_sha256']
 info=subprocess.check_output(['ocamlobjinfo',str(ci)],text=True)
 fresh_known_interfaces[known['unit']]=re.search(r'^\s*([0-9a-f]{32})\s+'+re.escape(known['unit'])+r'$',info,re.M).group(1)
# Include replayed prerequisite interfaces in fresh-import authentication.
for known in prerequisites:
 ci=Path(known['object']).with_suffix('.cmi');assert sha(ci)==known['interface_sha256']
 info=subprocess.check_output(['ocamlobjinfo',str(ci)],text=True)
 fresh_known_interfaces[known['unit']]=re.search(r'^\s*([0-9a-f]{32})\s+'+re.escape(known['unit'])+r'$',info,re.M).group(1)
for e in entries:
 ci=d/(e['unit'].lower()+'.cmi');assert sha(ci)==e['files']['.cmi']['sha256']
 info=subprocess.check_output(['ocamlobjinfo',str(ci)],text=True)
 fresh_known_interfaces[e['unit']]=re.search(r'^\s*([0-9a-f]{32})\s+'+re.escape(e['unit'])+r'$',info,re.M).group(1)
for e in entries:
 info=subprocess.check_output(['ocamlobjinfo',str(d/(e['unit'].lower()+'.cmo'))],text=True)
 actual_imports={name:crc for crc,name in re.findall(r'^\s*([0-9a-f]{32})\s+(\w+)$',info,re.M)}
 for name,crc in fresh_known_interfaces.items():
  if name in actual_imports:assert actual_imports[name]==crc,(e['unit'],name,'stale fresh import',actual_imports[name],crc)

log=b/'decoder-table-types-debug.log';offset=log.stat().st_size;seen='';start=time.monotonic();peak=0;floor=1<<50
assert all(not(t/'children').read_text().strip()for t in(proc/'task').iterdir())
assert not(b/'decoder-table-types-active.pid').exists()
assert int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0])>=2097152,'Prelaunch memory floor'
with(b/'decoder-table-types-queue').open('w')as f:f.write(' '.join(objects)+'\n')
while True:
 with log.open()as f:f.seek(offset);chunk=f.read();offset=f.tell()
 seen+=chunk
 if '[DECODER TABLE TYPES DEBUG READY]'in seen:break
 active=b/'decoder-table-types-active.pid'
 if active.exists():
  try:
   pid=int(active.read_text());rss=int(Path('/proc/'+str(pid)+'/status').read_text().split('VmRSS:')[1].split()[0]);av=int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0]);peak=max(peak,rss);floor=min(floor,av)
   if rss>1048576 or av<2097152 or time.monotonic()-start>180:os.kill(pid,signal.SIGTERM);seen+='\n[BASIS CONTAINER STATIC RESOURCE STOP] '+json.dumps({'rss_kib':rss,'available_kib':av,'elapsed_seconds':round(time.monotonic()-start,2),'peak_kib':peak,'minimum_available_kib':floor})+'\n';break
  except(FileNotFoundError,ProcessLookupError,IndexError):pass
 time.sleep(.1)
elapsed=round(time.monotonic()-start,2);target=r/'verification/logs/hol-projection-fitted-witness-typing-target.log';target.write_text(seen)
assert '[DECODER TABLE TYPES DEBUG PASS]'in seen and '[DECODER TABLE TYPES DEBUG FAIL]'not in seen,seen[-6000:]
for e in entries:
 n=e['unit'];src=r/'hol-light'/(n.lower()+'.ml');assert sha(src)==e['source_sha256'];assert sha(d/(n.lower()+'.cmo'))==e['files']['.cmo']['sha256'];assert sha(d/(n.lower()+'.cmi'))==e['files']['.cmi']['sha256']
 for th in exports[n]:assert re.search(r'VERIFIED\] '+th+r'\b',seen),th
j={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'The fitted raw constructor witness supplies actual generated selected-body typing; only source-used earlier field values need agree with their projections. Actual table installation and accepted record selection remain open.','exit_code':0,'new_module_count':len(entries),'new_theorem_count':sum(map(len,exports.values())),'module_exports':exports,'theorems':sum(exports.values(),[]),'source_sha256':{'hol-light/'+e['unit'].lower()+'.ml':e['source_sha256']for e in entries},'object_sha256':{e['unit']+'.cmo':e['files']['.cmo']['sha256']for e in entries},'interface_sha256':{e['unit']+'.cmi':e['files']['.cmi']['sha256']for e in entries},'log':'logs/'+target.name,'kernel_log_sha256':sha(target),'elapsed_seconds':elapsed,'peak_kib':peak,'minimum_available_kib':floor,'bootstrap_checkpoint':str(boot.relative_to(r)),'bootstrap_checkpoint_sha256':sha(boot),'runner_registration':'pending','fresh_compilations':entries,'prerequisites':prerequisites}
(r/'verification/logs/hol-projection-fitted-witness-typing-checkpoint.json').write_text(json.dumps(j,indent=2)+'\n');print('PASS basis container static',len(entries),'modules',sum(map(len,exports.values())),'exports',elapsed,'seconds',peak,'KiB',flush=True)
