from pathlib import Path
import json,hashlib,re,time,os,signal,datetime,subprocess
r=Path('/work/port');b=Path('/tmp/conleche-field-debug');d=Path('/tmp/conleche-executed-nested-iota-debug');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
entries=json.loads(Path('/tmp/hol-executed-nested-iota-compiled.json').read_text());boot=r/'verification/logs/hol-decoder-eta2-warm-checkpoint.json';bootstrap=json.loads(boot.read_text());loaded=set(bootstrap['baseline_units']);exports={};objects=[]
prerequisites=[]
for rec,folder,names in [('hol-eta-build-family-checkpoint.json','conleche-eta-build-family-debug',['Source_eta_build_family','Source_accepted_eta_build_family']),('hol-eta-execution-checkpoint.json','conleche-eta-execution-debug',['Source_major_eta_execution']),('hol-eta-build-sound-checkpoint.json','conleche-eta-build-sound-debug',['Source_eta_build_fabrication','Source_eta_build_fabrication_red','Source_major_eta_build_sound']),('hol-major-dispatch-checkpoint.json','conleche-major-dispatch-debug',['Source_major_eta_guards','Source_major_noneta_execution','Source_major_noneta_typed_sound','Source_major_conversion_execution']),('hol-prepare-construction-checkpoint.json','conleche-prepare-construction-debug',['Source_major_construction_sound','Source_prepare_construction_sound']),('hol-eta-build-preservation-checkpoint.json','conleche-eta-build-preservation-debug',['Source_rec_eta_build'])]:
 pp=r/'verification/logs'/rec;pj=json.loads(pp.read_text());pd=Path('/tmp')/folder
 assert pj['exit_code']==0 and sha(r/'verification'/pj['log'])==pj['kernel_log_sha256']
 for pn in names:
  assert sha(r/'hol-light'/(pn.lower()+'.ml'))==pj['source_sha256']['hol-light/'+pn.lower()+'.ml']
  for ext,key in [('.cmo','object_sha256'),('.cmi','interface_sha256')]:assert sha(pd/(pn.lower()+ext))==pj[key][pn+ext]
  objects.append(str(pd/(pn.lower()+'.cmo')));loaded.add(pn)
 prerequisites.append({'checkpoint':str(pp.relative_to(r)),'sha256':sha(pp),'units':names})
legacy_path=r/'verification/logs/hol-stored-rec-iota-rule-checkpoint.json'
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
legacy_nonpoint_prerequisites=[]
for pn in legacy['runtime_order']:
 if pn in loaded:continue
 src=r/'hol-light'/(pn.lower()+'.ml');obj=b/(pn.lower()+'.cmo');cmi=obj.with_suffix('.cmi')
 assert sha(src)==legacy['runtime_source_sha256']['hol-light/'+src.name]
 assert sha(obj)==legacy['runtime_object_sha256'][pn+'.cmo']
 info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);assert 'Source_nested_prepared_decoder'not in info
 deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(pn,set(deps)-loaded)
 legacy_nonpoint_prerequisites.append({'unit':pn,'source_sha256':sha(src),'object_sha256':sha(obj),'interface_sha256':sha(cmi),'objinfo':info})
 objects.append(str(obj));loaded.add(pn)
prerequisites.append({'checkpoint':str(legacy_path.relative_to(r)),'sha256':sha(legacy_path),'units':[x['unit']for x in legacy_nonpoint_prerequisites]})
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
pp=r/'verification/logs/hol-selected-nonpoint-iota-checkpoint.json';pj=json.loads(pp.read_text());pd=Path('/tmp/conleche-selected-nonpoint-iota-debug');pn='Source_selected_nonpoint_iota'
assert pj['exit_code']==0 and sha(r/'verification'/pj['log'])==pj['kernel_log_sha256']
assert sha(r/'hol-light'/(pn.lower()+'.ml'))==pj['source_sha256']['hol-light/'+pn.lower()+'.ml']
for ext,key in [('.cmo','object_sha256'),('.cmi','interface_sha256')]:assert sha(pd/(pn.lower()+ext))==pj[key][pn+ext]
objects.append(str(pd/(pn.lower()+'.cmo')));loaded.add(pn)
prerequisites.append({'checkpoint':str(pp.relative_to(r)),'sha256':sha(pp),'units':[pn]})
for rec,folder,names in [('hol-executed-nonpoint-iota-checkpoint.json', 'conleche-executed-nonpoint-iota-debug', ['Source_prepared_nonpoint_iota']), ('hol-prepared-nested-iota-checkpoint.json', 'conleche-prepared-nested-iota-debug', ['Source_prepared_nested_iota']), ('hol-single-nullary-decoder-checkpoint.json', 'conleche-single-nullary-decoder-debug', ['Source_ctor_k_shape', 'Source_stored_single_nullary_shape', 'Source_single_nullary_decoder']), ('hol-k-capability-checkpoint.json', 'conleche-k-capability-debug', ['Source_k_capability_state', 'Source_k_capability_install', 'Source_k_capability_fold']), ('hol-k-runtime-support-checkpoint.json', 'conleche-k-runtime-support-debug', ['Source_stored_rule_field_result', 'Source_stored_ctor_raw_head', 'Source_stored_rule_k_origin', 'Source_stored_k_nullary_fields']), ('hol-stored-k-decoder-checkpoint.json', 'conleche-stored-k-decoder-debug', ['Source_stored_k_decoder']), ('hol-selected-k-iota-checkpoint.json', 'conleche-selected-k-iota-debug', ['Source_selected_k_iota']), ('hol-former-sort-guard-checkpoint.json', 'conleche-former-sort-guard-debug', ['Source_former_sort_guard']), ('hol-sort-capability-checkpoint.json', 'conleche-sort-capability-debug', ['Source_sort_capability_state', 'Source_sort_capability_install', 'Source_sort_capability_fold']), ('hol-k-runtime-support-checkpoint.json', 'conleche-k-runtime-support-debug', ['Source_stored_ctor_raw_head']), ('hol-nonprop-runtime-checkpoint.json', 'conleche-nonprop-runtime-debug', ['Source_stored_nonprop_level', 'Source_stored_fire_expected_levels', 'Source_stored_carrier_nonpoint']), ('hol-nonprop-metadata-checkpoint.json', 'conleche-nonprop-metadata-debug', ['Source_generated_ctor_target_levels', 'Source_sort_accepted_recursor_state', 'Source_stored_nonprop_caller_level']), ('hol-accepted-nonprop-major-checkpoint.json', 'conleche-accepted-nonprop-major-debug', ['Source_accepted_nonprop_major'])]:
 pp=r/'verification/logs'/rec;pj=json.loads(pp.read_text());pd=Path('/tmp')/folder
 assert pj['exit_code']==0 and sha(r/'verification'/pj['log'])==pj['kernel_log_sha256']
 for pn in names:
  assert sha(r/'hol-light'/(pn.lower()+'.ml'))==pj['source_sha256']['hol-light/'+pn.lower()+'.ml']
  for ext,key in [('.cmo','object_sha256'),('.cmi','interface_sha256')]:assert sha(pd/(pn.lower()+ext))==pj[key][pn+ext]
  if pn in loaded:continue
  info=subprocess.check_output(['ocamlobjinfo',str(pd/(pn.lower()+'.cmo'))],text=True);deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(pn,set(deps)-loaded)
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
   if rss>1048576 or av<2097152 or time.monotonic()-start>180:os.kill(pid,signal.SIGTERM);seen+='\n[EXECUTED NESTED IOTA RESOURCE STOP] '+json.dumps({'rss_kib':rss,'available_kib':av,'elapsed_seconds':round(time.monotonic()-start,2),'peak_kib':peak,'minimum_available_kib':floor})+'\n';break
  except(FileNotFoundError,ProcessLookupError,IndexError):pass
 time.sleep(.1)
elapsed=round(time.monotonic()-start,2);target=r/'verification/logs/hol-executed-nested-iota-target.log';target.write_text(seen)
assert '[DECODER ETA2 DEBUG PASS]'in seen and '[DECODER ETA2 DEBUG FAIL]'not in seen,seen[-6000:]
for e in entries:
 n=e['unit'];src=r/'hol-light'/(n.lower()+'.ml');assert sha(src)==e['source_sha256'];assert sha(d/(n.lower()+'.cmo'))==e['files']['.cmo']['sha256'];assert sha(d/(n.lower()+'.cmi'))==e['files']['.cmi']['sha256']
 for th in exports[n]:assert re.search(r'VERIFIED\] '+th+r'\b',seen),th
for item in legacy_prerequisites+legacy_nonpoint_prerequisites:
 pn=item['unit'];assert sha(r/'hol-light'/(pn.lower()+'.ml'))==item['source_sha256']
 assert sha(b/(pn.lower()+'.cmo'))==item['object_sha256'];assert sha(b/(pn.lower()+'.cmi'))==item['interface_sha256']
j={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'Every actual successful nested-row recursor dispatch computes its constructed graph, covering checked case3, K and non-propositional branches. Exact selected constructor/rule/preparation witnesses and guard invariants derive from execution and declaration history. Original-major nonpointness, selected branch flags and preparation reduction are not hypotheses. Static supported-state coverage, prior builtin/construction state, fitted graph kit and lower-fuel callback soundness remain explicit.','exit_code':0,'new_module_count':len(entries),'new_theorem_count':sum(map(len,exports.values())),'module_exports':exports,'theorems':sum(exports.values(),[]),'source_sha256':{'hol-light/'+e['unit'].lower()+'.ml':e['source_sha256']for e in entries},'object_sha256':{e['unit']+'.cmo':e['files']['.cmo']['sha256']for e in entries},'interface_sha256':{e['unit']+'.cmi':e['files']['.cmi']['sha256']for e in entries},'log':'logs/'+target.name,'kernel_log_sha256':sha(target),'elapsed_seconds':elapsed,'peak_kib':peak,'minimum_available_kib':floor,'bootstrap_checkpoint':str(boot.relative_to(r)),'bootstrap_checkpoint_sha256':sha(boot),'runner_registration':'pending','fresh_compilations':entries,'prerequisites':prerequisites,'retained_sealed_prerequisites':legacy_prerequisites+legacy_nonpoint_prerequisites,'retained_interface_note':'The nine retained prerequisite source/object pairs match the sealed 2026-11-21 receipt. Current interface copies are hash-recorded and checked by the original-name dynamic kernel replay; they are not claimed to be a final all-source rebuild.'}
(r/'verification/logs/hol-executed-nested-iota-checkpoint.json').write_text(json.dumps(j,indent=2)+'\n');print('PASS executed nested iota',len(entries),'modules',sum(map(len,exports.values())),'exports',elapsed,'seconds',peak,'KiB',flush=True)
