from pathlib import Path
import json,hashlib,re,time,os,signal,datetime,subprocess
r=Path('/work/port');b=Path('/tmp/conleche-field-debug');d=Path('/tmp/conleche-container-history-recursive-inputs-debug');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
entries=json.loads(Path('/tmp/hol-container-history-recursive-inputs-compiled.json').read_text());boot=r/'verification/logs/hol-decoder-ctor-complete-warm-checkpoint.json';bootstrap=json.loads(boot.read_text());loaded=set(bootstrap['baseline_units']);exports={};objects=[]
prerequisites=[]
assert Path('/proc/'+str(bootstrap['parent_pid'])+'/status').exists(),'Retained history parent is not live'
assert sha(boot)=='1b1b38d9cd19ca072dc66d542bfa8dbb50e48215660f6f22506650197e609283'
saved=bootstrap['parent_identity'];proc=Path('/proc')/str(bootstrap['parent_pid']);stat=(proc/'stat').read_text().rsplit(')',1)[1].split()
assert int(stat[19])==saved['start_ticks']
assert (proc/'cmdline').read_bytes().replace(bytes([0]),b' ').decode()==saved['command']
assert sha(r/bootstrap['parent_identity_receipt'])==bootstrap['parent_identity_receipt_sha256']
for ext,key in [('.ml','server_source_sha256'),('.cmo','server_object_sha256'),('.cmi','server_interface_sha256')]:assert sha(Path('/tmp/conleche-decoder-ctor-complete')/('decoder_ctor_complete_server'+ext))==bootstrap[key]

for cohort in ['eta-available-preparation', 'available-history-services', 'former-history-support','former-history-state','history-former-foundation','history-constructor-01','history-constructor-02','history-constructor-03','container-prior-fuel','recorded-container-state','container-store-scope','ctor-fold-container-scope','positive-container-coverage','container-prior-selection','container-prior-dispatch','container-guarded-cases']:
 receipt=r/('verification/logs/hol-'+cohort+'-checkpoint.json');pj=json.loads(receipt.read_text());pd=Path('/tmp/conleche-'+cohort+'-debug')
 assert pj['exit_code']==0 and sha(r/'verification'/pj['log'])==pj['kernel_log_sha256']
 for n in (["Source_container_call_records"] if cohort=='container-call-records' else pj['module_exports']):
  src=r/'hol-light'/(n.lower()+'.ml');obj=pd/(n.lower()+'.cmo');cmi=obj.with_suffix('.cmi')
  assert sha(src)==pj['source_sha256']['hol-light/'+src.name]
  assert sha(obj)==pj['object_sha256'][n+'.cmo'];assert sha(cmi)==pj['interface_sha256'][n+'.cmi']
  info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);assert 'Source_nested_prepared_decoder'not in info
  deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(n,set(deps)-loaded)
  prerequisites.append({'unit':n,'checkpoint':str(receipt.relative_to(r)),'checkpoint_sha256':sha(receipt),'source_sha256':sha(src),'object_sha256':sha(obj),'interface_sha256':sha(cmi),'object':str(obj)})
  
  if n not in loaded:objects.append(str(obj));loaded.add(n)

# Exact sealed Forward source import; no source or prior receipt is rewritten.
for n,cohort in [('Source_positivity_tree','positivity-node-frames'),('Source_positivity_derivation','positivity-node-frames'),('Source_positivity_node_structure','positivity-node-frames'),('Source_positivity_field_leaf','positivity-field-leaf'),('Source_positivity_container_positive','positivity-container-positive')]:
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

for cohort in ['container-prior-gates', 'native-eq-datum', 'native-eq-signature', 'native-eq-core', 'class-seed-positive', 'selected-name-records']:
 receipt=r/('verification/logs/hol-'+cohort+'-checkpoint.json');pj=json.loads(receipt.read_text());pd=Path('/tmp/conleche-'+cohort+'-debug')
 assert pj['exit_code']==0 and sha(r/'verification'/pj['log'])==pj['kernel_log_sha256']
 for n in (["Source_container_call_records"] if cohort=='container-call-records' else pj['module_exports']):
  src=r/'hol-light'/(n.lower()+'.ml');obj=pd/(n.lower()+'.cmo');cmi=obj.with_suffix('.cmi')
  assert sha(src)==pj['source_sha256']['hol-light/'+src.name]
  assert sha(obj)==pj['object_sha256'][n+'.cmo'];assert sha(cmi)==pj['interface_sha256'][n+'.cmi']
  info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);assert 'Source_nested_prepared_decoder'not in info
  deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(n,set(deps)-loaded)
  prerequisites.append({'unit':n,'checkpoint':str(receipt.relative_to(r)),'checkpoint_sha256':sha(receipt),'source_sha256':sha(src),'object_sha256':sha(obj),'interface_sha256':sha(cmi),'object':str(obj)})
  if n not in loaded:objects.append(str(obj));loaded.add(n)

for cohort in ['pass-positive-container', 'positive-major-metadata']:
 receipt=r/('verification/logs/hol-'+cohort+'-checkpoint.json');pj=json.loads(receipt.read_text());pd=Path('/tmp/conleche-'+cohort+'-debug')
 assert pj['exit_code']==0 and sha(r/'verification'/pj['log'])==pj['kernel_log_sha256']
 for n in (["Source_container_call_records"] if cohort=='container-call-records' else pj['module_exports']):
  src=r/'hol-light'/(n.lower()+'.ml');obj=pd/(n.lower()+'.cmo');cmi=obj.with_suffix('.cmi')
  assert sha(src)==pj['source_sha256']['hol-light/'+src.name]
  assert sha(obj)==pj['object_sha256'][n+'.cmo'];assert sha(cmi)==pj['interface_sha256'][n+'.cmi']
  info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);assert 'Source_nested_prepared_decoder'not in info
  deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(n,set(deps)-loaded)
  prerequisites.append({'unit':n,'checkpoint':str(receipt.relative_to(r)),'checkpoint_sha256':sha(receipt),'source_sha256':sha(src),'object_sha256':sha(obj),'interface_sha256':sha(cmi),'object':str(obj)})
  if n not in loaded:objects.append(str(obj));loaded.add(n)

for cohort in ['container-selected-records', 'container-callee-metadata', 'container-call-records']:
 receipt=r/('verification/logs/hol-'+cohort+'-checkpoint.json');pj=json.loads(receipt.read_text());pd=Path('/tmp/conleche-'+cohort+'-debug')
 assert pj['exit_code']==0 and sha(r/'verification'/pj['log'])==pj['kernel_log_sha256']
 for n in (["Source_container_call_records"] if cohort=='container-call-records' else pj['module_exports']):
  src=r/'hol-light'/(n.lower()+'.ml');obj=pd/(n.lower()+'.cmo');cmi=obj.with_suffix('.cmi')
  assert sha(src)==pj['source_sha256']['hol-light/'+src.name]
  assert sha(obj)==pj['object_sha256'][n+'.cmo'];assert sha(cmi)==pj['interface_sha256'][n+'.cmi']
  info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);assert 'Source_nested_prepared_decoder'not in info
  deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(n,set(deps)-loaded)
  prerequisites.append({'unit':n,'checkpoint':str(receipt.relative_to(r)),'checkpoint_sha256':sha(receipt),'source_sha256':sha(src),'object_sha256':sha(obj),'interface_sha256':sha(cmi),'object':str(obj)})
  if n not in loaded:objects.append(str(obj));loaded.add(n)

for cohort in ['container-runtime-records']:
 receipt=r/('verification/logs/hol-'+cohort+'-checkpoint.json');pj=json.loads(receipt.read_text());pd=Path('/tmp/conleche-'+cohort+'-debug')
 assert pj['exit_code']==0 and sha(r/'verification'/pj['log'])==pj['kernel_log_sha256']
 for n in (["Source_container_call_records"] if cohort=='container-call-records' else pj['module_exports']):
  src=r/'hol-light'/(n.lower()+'.ml');obj=pd/(n.lower()+'.cmo');cmi=obj.with_suffix('.cmi')
  assert sha(src)==pj['source_sha256']['hol-light/'+src.name]
  assert sha(obj)==pj['object_sha256'][n+'.cmo'];assert sha(cmi)==pj['interface_sha256'][n+'.cmi']
  info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);assert 'Source_nested_prepared_decoder'not in info
  deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(n,set(deps)-loaded)
  prerequisites.append({'unit':n,'checkpoint':str(receipt.relative_to(r)),'checkpoint_sha256':sha(receipt),'source_sha256':sha(src),'object_sha256':sha(obj),'interface_sha256':sha(cmi),'object':str(obj)})
  if n not in loaded:objects.append(str(obj));loaded.add(n)

for cohort in ['container-decoded-records', 'container-decoded-fits', 'container-decoded-conclusion', 'container-typed-call', 'container-graph-bound', 'container-graph-step', 'container-rule-metadata', 'container-rule-recursion', 'container-rule-readings', 'container-rule-results', 'container-runtime-decoders', 'container-runtime-execution', 'container-history-services', 'history-static-state', 'history-retained', 'history-basis', 'container-history-preservation', 'container-history-growth', 'container-former-history', 'container-nonrecursive-former-history', 'container-history-fullfit01', 'container-history-fullfit02', 'container-history-fullfit03', 'container-history-fullfit04']:
 receipt=r/('verification/logs/hol-'+cohort+'-checkpoint.json');pj=json.loads(receipt.read_text());pd=Path('/tmp/conleche-'+cohort+'-debug')
 assert pj['exit_code']==0 and sha(r/'verification'/pj['log'])==pj['kernel_log_sha256']
 for n in (["Source_container_call_records"] if cohort=='container-call-records' else pj['module_exports']):
  src=r/'hol-light'/(n.lower()+'.ml');obj=pd/(n.lower()+'.cmo');cmi=obj.with_suffix('.cmi')
  assert sha(src)==pj['source_sha256']['hol-light/'+src.name]
  assert sha(obj)==pj['object_sha256'][n+'.cmo'];assert sha(cmi)==pj['interface_sha256'][n+'.cmi']
  info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);assert 'Source_nested_prepared_decoder'not in info
  deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(n,set(deps)-loaded)
  prerequisites.append({'unit':n,'checkpoint':str(receipt.relative_to(r)),'checkpoint_sha256':sha(receipt),'source_sha256':sha(src),'object_sha256':sha(obj),'interface_sha256':sha(cmi),'object':str(obj)})
  if n not in loaded:objects.append(str(obj));loaded.add(n)

# Exact generic full-fit lemmas only; the old broad accepted wrapper is not imported.
for n in ['Source_recursive_full_fit_mono','Source_recorded_full_fit_mono']:
 receipt=r/'verification/logs/hol-accepted-recursive-full-fit-checkpoint.json';pj=json.loads(receipt.read_text());src=r/'hol-light'/(n.lower()+'.ml');obj=b/(n.lower()+'.cmo');cmi=obj.with_suffix('.cmi')
 assert pj['status']=='target_kernel_passed_full_audit_pending'
 assert sha(r/pj['target_log'])==pj['target_log_sha256']
 assert sha(src)==pj['target_objects'][n]['.ml'];assert sha(obj)==pj['target_objects'][n]['.cmo'];assert sha(cmi)==pj['target_objects'][n]['.cmi']
 info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(n,set(deps)-loaded)
 prerequisites.append({'unit':n,'checkpoint':str(receipt.relative_to(r)),'checkpoint_sha256':sha(receipt),'source_sha256':sha(src),'object_sha256':sha(obj),'interface_sha256':sha(cmi),'object':str(obj)})
 if n not in loaded:objects.append(str(obj));loaded.add(n)

# Exact existing constructor-value closure. Original receipt has no historical CMI SHA.
auxpath=r/'verification/logs/hol-block04-value-prerequisites-preflight.json'
assert sha(auxpath)=='81ebddb319376e88cd05b9963e07a3485379e8bf0269ee4bf9d7b879d71429fc'
aux=json.loads(auxpath.read_text());assert sha(r/aux['origin_receipt'])==aux['origin_receipt_sha256']
assert sha(r/aux['origin_log'])==aux['origin_log_sha256'];aux_known_interfaces={}
for ae in aux['entries']:
 n=ae['unit']
 for k in ['source','object','interface']:assert sha(Path(ae[k]))==ae[k+'_sha256']
 info=subprocess.check_output(['ocamlobjinfo',ae['object']],text=True)
 imports={name:crc for crc,name in re.findall(r'^\s*([0-9a-f]{32})\s+(\w+)$',info,re.M)}
 ii=subprocess.check_output(['ocamlobjinfo',ae['interface']],text=True)
 crc=re.search(r'^\s*([0-9a-f]{32})\s+'+re.escape(n)+r'$',ii,re.M).group(1)
 assert crc==imports[n]==ae['sealed_object_self_crc'];aux_known_interfaces[n]=crc
 deps=set(info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split())
 assert deps<=loaded,(n,deps-loaded)
 prerequisites.append({'unit':n,'checkpoint':aux['origin_receipt'],'checkpoint_sha256':aux['origin_receipt_sha256'],'source_sha256':ae['source_sha256'],'object_sha256':ae['object_sha256'],'interface_sha256':ae['interface_sha256'],'object':ae['object'],'interface_authentication':aux['limitation'],'admission_receipt':str(auxpath.relative_to(r)),'admission_sha256':sha(auxpath)})
 if n not in loaded:objects.append(ae['object']);loaded.add(n)
for ae in aux['entries']:
 info=subprocess.check_output(['ocamlobjinfo',ae['object']],text=True)
 imports={name:crc for crc,name in re.findall(r'^\s*([0-9a-f]{32})\s+(\w+)$',info,re.M)}
 for n,crc in aux_known_interfaces.items():
  if n in imports:assert imports[n]==crc,(ae['unit'],n,'sealed auxiliary interface mismatch')

# Exact existing constructor-parameter closure. Original receipt has no historical CMI SHA.
parameterpath=r/'verification/logs/hol-static-companions-prerequisites-preflight.json'
assert sha(parameterpath)=='3117c93a577b5bfeb684eaed9acaaf865b5d1b2c83ffb40b28b29f0716f68354'
parameter_aux=json.loads(parameterpath.read_text());assert sha(r/parameter_aux['origin_receipt'])==parameter_aux['origin_receipt_sha256']
assert sha(r/parameter_aux['origin_log'])==parameter_aux['origin_log_sha256'];parameter_known_interfaces={}
for ae in parameter_aux['entries']:
 n=ae['unit']
 for k in ['source','object','interface']:assert sha(Path(ae[k]))==ae[k+'_sha256']
 info=subprocess.check_output(['ocamlobjinfo',ae['object']],text=True)
 imports={name:crc for crc,name in re.findall(r'^\s*([0-9a-f]{32})\s+(\w+)$',info,re.M)}
 ii=subprocess.check_output(['ocamlobjinfo',ae['interface']],text=True)
 crc=re.search(r'^\s*([0-9a-f]{32})\s+'+re.escape(n)+r'$',ii,re.M).group(1)
 assert crc==imports[n]==ae['sealed_object_self_crc'];parameter_known_interfaces[n]=crc
 deps=set(info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split())
 assert deps<=loaded,(n,deps-loaded)
 prerequisites.append({'unit':n,'checkpoint':parameter_aux['origin_receipt'],'checkpoint_sha256':parameter_aux['origin_receipt_sha256'],'source_sha256':ae['source_sha256'],'object_sha256':ae['object_sha256'],'interface_sha256':ae['interface_sha256'],'object':ae['object'],'interface_authentication':parameter_aux['limitation'],'admission_receipt':str(parameterpath.relative_to(r)),'admission_sha256':sha(parameterpath)})
 if n not in loaded:objects.append(ae['object']);loaded.add(n)
for ae in parameter_aux['entries']:
 info=subprocess.check_output(['ocamlobjinfo',ae['object']],text=True)
 imports={name:crc for crc,name in re.findall(r'^\s*([0-9a-f]{32})\s+(\w+)$',info,re.M)}
 for n,crc in parameter_known_interfaces.items():
  if n in imports:assert imports[n]==crc,(ae['unit'],n,'sealed auxiliary interface mismatch')

for cohort in ['container-history-fullfit05', 'container-history-construct01', 'container-history-construct02', 'container-history-construct03', 'container-history-construct04', 'container-history-construct05', 'container-history-construct06', 'container-history-construct07', 'container-history-construct08', 'container-history-block01', 'container-history-block02', 'container-history-block03', 'container-history-block04', 'container-history-static-companions', 'container-store-scope', 'container-expansion-state', 'native-eq-carrier', 'native-eq-value', 'native-eq-former-record', 'native-eq-ctor-domain', 'native-eq-basis-record', 'native-eq-canonical', 'native-eq-companions', 'native-eq-ctor-value', 'native-eq-return', 'native-eq-parameters', 'native-eq-basis-static', 'container-supported-transfer', 'basis-container-retention', 'basis-container-scope', 'native-container-counts', 'basis-container-state', 'container-static-state', 'basis-container-static', 'container-history-initialization']:
 receipt=r/('verification/logs/hol-'+cohort+'-checkpoint.json');pj=json.loads(receipt.read_text());pd=Path('/tmp/conleche-'+cohort+'-debug')
 assert pj['exit_code']==0 and sha(r/'verification'/pj['log'])==pj['kernel_log_sha256']
 for n in (["Source_container_call_records"] if cohort=='container-call-records' else pj['module_exports']):
  src=r/'hol-light'/(n.lower()+'.ml');obj=pd/(n.lower()+'.cmo');cmi=obj.with_suffix('.cmi')
  assert sha(src)==pj['source_sha256']['hol-light/'+src.name]
  assert sha(obj)==pj['object_sha256'][n+'.cmo'];assert sha(cmi)==pj['interface_sha256'][n+'.cmi']
  info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);assert 'Source_nested_prepared_decoder'not in info
  deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(n,set(deps)-loaded)
  prerequisites.append({'unit':n,'checkpoint':str(receipt.relative_to(r)),'checkpoint_sha256':sha(receipt),'source_sha256':sha(src),'object_sha256':sha(obj),'interface_sha256':sha(cmi),'object':str(obj)})
  if n not in loaded:objects.append(str(obj));loaded.add(n)

# Check the exact interfaces of the newly sealed split prerequisites before Dynlink.
known_interfaces={}
for co in ['container-rule-metadata','container-rule-recursion','container-rule-readings','container-rule-results','container-runtime-decoders','container-runtime-execution','container-history-services','container-history-growth']:
 cp=r/'verification/logs'/('hol-'+co+'-checkpoint.json');pj=json.loads(cp.read_text())
 for unit in pj['module_exports']:
  cmi=Path('/tmp/conleche-'+co+'-debug')/(unit.lower()+'.cmi')
  assert sha(cmi)==pj['interface_sha256'][unit+'.cmi']
  ii=subprocess.check_output(['ocamlobjinfo',str(cmi)],text=True)
  known_interfaces[unit]=re.search(r'^\s*([0-9a-f]{32})\s+'+re.escape(unit)+r'$',ii,re.M).group(1)
for cohort in ['container-history-complete-constructors']:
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

# Exact existing one-unit exact generator closure. Original receipt has no historical CMI SHA.
generation_path=r/'verification/logs/hol-recursive-inputs-generation-prerequisite-preflight.json'
assert sha(generation_path)=='fe7cf2a10bc0df0c16a3ce52abac21e19413a45c1532f4ecae7b8bc6d732838e'
generation_aux=json.loads(generation_path.read_text());assert sha(r/generation_aux['origin_receipt'])==generation_aux['origin_receipt_sha256']
assert sha(r/generation_aux['origin_log'])==generation_aux['origin_log_sha256'];generation_known_interfaces={}
for ae in generation_aux['entries']:
 n=ae['unit']
 for k in ['source','object','interface']:assert sha(Path(ae[k]))==ae[k+'_sha256']
 info=subprocess.check_output(['ocamlobjinfo',ae['object']],text=True)
 imports={name:crc for crc,name in re.findall(r'^\s*([0-9a-f]{32})\s+(\w+)$',info,re.M)}
 ii=subprocess.check_output(['ocamlobjinfo',ae['interface']],text=True)
 crc=re.search(r'^\s*([0-9a-f]{32})\s+'+re.escape(n)+r'$',ii,re.M).group(1)
 assert crc==imports[n]==ae['sealed_object_self_crc'];generation_known_interfaces[n]=crc
 deps=set(info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split())
 assert deps<=loaded,(n,deps-loaded)
 prerequisites.append({'unit':n,'checkpoint':generation_aux['origin_receipt'],'checkpoint_sha256':generation_aux['origin_receipt_sha256'],'source_sha256':ae['source_sha256'],'object_sha256':ae['object_sha256'],'interface_sha256':ae['interface_sha256'],'object':ae['object'],'interface_authentication':generation_aux['limitation'],'admission_receipt':str(generation_path.relative_to(r)),'admission_sha256':sha(generation_path)})
 if n not in loaded:objects.append(ae['object']);loaded.add(n)
for ae in generation_aux['entries']:
 info=subprocess.check_output(['ocamlobjinfo',ae['object']],text=True)
 imports={name:crc for crc,name in re.findall(r'^\s*([0-9a-f]{32})\s+(\w+)$',info,re.M)}
 for n,crc in generation_known_interfaces.items():
  if n in imports:assert imports[n]==crc,(ae['unit'],n,'sealed auxiliary interface mismatch')

for e in entries:
 unit=e['unit'];ii=subprocess.check_output(['ocamlobjinfo',str(d/(unit.lower()+'.cmo'))],text=True)
 imported={name:crc for crc,name in re.findall(r'^\s*([0-9a-f]{32})\s+(\w+)$',ii,re.M)}
 for dep,crc in known_interfaces.items():
  if dep in imported:assert imported[dep]==crc,(unit,dep,'inconsistent sealed interface',imported[dep],crc)

for e in entries:
 n=e['unit'];src=r/'hol-light'/(n.lower()+'.ml');obj=d/(n.lower()+'.cmo');assert sha(src)==e['source_sha256'];assert sha(obj)==e['files']['.cmo']['sha256'];assert sha(obj.with_suffix('.cmi'))==e['files']['.cmi']['sha256'];assert n not in loaded
 info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);assert 'Source_nested_prepared_decoder'not in info
 deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(n,set(deps)-loaded)
 exports[n]=re.findall(r'"([A-Z][A-Z0-9_]+)"\s*,\s*\1',src.read_text());assert exports[n];objects.append(str(obj));loaded.add(n)
# Compare fresh object imports with the exact current sealed warm interfaces.
# Dynlink remains the independent runtime consistency check.
fresh_known_interfaces=dict(aux_known_interfaces);fresh_known_interfaces.update(parameter_known_interfaces)
for known in bootstrap['source_receipts']:
 ci=Path(known['interface']);assert sha(ci)==known['interface_sha256']
 info=subprocess.check_output(['ocamlobjinfo',str(ci)],text=True)
 fresh_known_interfaces[known['unit']]=re.search(r'^\s*([0-9a-f]{32})\s+'+re.escape(known['unit'])+r'$',info,re.M).group(1)
# Authenticate imports from every exact sealed prerequisite replay.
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

log=b/'decoder-ctor-complete-debug.log';offset=log.stat().st_size;seen='';start=time.monotonic();peak=0;floor=1<<50
assert all(not(t/'children').read_text().strip()for t in(proc/'task').iterdir())
assert not(b/'decoder-ctor-complete-active.pid').exists()
assert int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0])>=2097152,'Prelaunch memory floor'
with(b/'decoder-ctor-complete-queue').open('w')as f:f.write(' '.join(objects)+'\n')
while True:
 with log.open()as f:f.seek(offset);chunk=f.read();offset=f.tell()
 seen+=chunk
 if '[DECODER CTOR COMPLETE DEBUG READY]'in seen:break
 active=b/'decoder-ctor-complete-active.pid'
 if active.exists():
  try:
   pid=int(active.read_text());rss=int(Path('/proc/'+str(pid)+'/status').read_text().split('VmRSS:')[1].split()[0]);av=int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0]);peak=max(peak,rss);floor=min(floor,av)
   if rss>1048576 or av<2097152 or time.monotonic()-start>180:os.kill(pid,signal.SIGTERM);seen+='\n[CONTAINER HISTORY FULLFIT RESOURCE STOP] '+json.dumps({'rss_kib':rss,'available_kib':av,'elapsed_seconds':round(time.monotonic()-start,2),'peak_kib':peak,'minimum_available_kib':floor})+'\n';break
  except(FileNotFoundError,ProcessLookupError,IndexError):pass
 time.sleep(.1)
elapsed=round(time.monotonic()-start,2);target=r/'verification/logs/hol-container-history-recursive-inputs-target.log';target.write_text(seen)
assert '[DECODER CTOR COMPLETE DEBUG PASS]'in seen and '[DECODER CTOR COMPLETE DEBUG FAIL]'not in seen,seen[-6000:]
for e in entries:
 n=e['unit'];src=r/'hol-light'/(n.lower()+'.ml');assert sha(src)==e['source_sha256'];assert sha(d/(n.lower()+'.cmo'))==e['files']['.cmo']['sha256'];assert sha(d/(n.lower()+'.cmi'))==e['files']['.cmi']['sha256']
 for th in exports[n]:assert re.search(r'VERIFIED\] '+th+r'\b',seen),th
j={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'Actual accepted block pass and recursor checker produce complete native constructor history and the exact generator inputs. General block tail, fitted graph kit, and declaration fold remain open.','exit_code':0,'new_module_count':len(entries),'new_theorem_count':sum(map(len,exports.values())),'module_exports':exports,'theorems':sum(exports.values(),[]),'source_sha256':{'hol-light/'+e['unit'].lower()+'.ml':e['source_sha256']for e in entries},'object_sha256':{e['unit']+'.cmo':e['files']['.cmo']['sha256']for e in entries},'interface_sha256':{e['unit']+'.cmi':e['files']['.cmi']['sha256']for e in entries},'log':'logs/'+target.name,'kernel_log_sha256':sha(target),'elapsed_seconds':elapsed,'peak_kib':peak,'minimum_available_kib':floor,'bootstrap_checkpoint':str(boot.relative_to(r)),'bootstrap_checkpoint_sha256':sha(boot),'runner_registration':'pending','fresh_compilations':entries,'prerequisites':prerequisites}
(r/'verification/logs/hol-container-history-recursive-inputs-checkpoint.json').write_text(json.dumps(j,indent=2)+'\n');print('PASS container-history-recursive-inputs',len(entries),'modules',sum(map(len,exports.values())),'exports',elapsed,'seconds',peak,'KiB',flush=True)
