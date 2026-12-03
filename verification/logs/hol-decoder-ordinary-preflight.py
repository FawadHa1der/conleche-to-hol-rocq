from pathlib import Path
import json,hashlib,subprocess,re
r=Path('/work/port');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();boot=r/'verification/logs/hol-decoder-ctors-warm-checkpoint.json';base=json.loads(boot.read_text());loaded=set(base['baseline_units']);entries=[];verifiers=[]
assert sha(boot)=='fb95abe1da2999c39671e4ef9a1e74331e720c46cf3a8533c76ad24e09d5b187'
cohorts=['container-history-construct02', 'container-history-construct03', 'history-static-state', 'history-retained', 'history-basis', 'container-prior-gates', 'container-store-scope', 'native-container-counts', 'basis-container-retention', 'basis-container-scope', 'native-eq-datum', 'native-eq-signature', 'native-eq-core', 'native-eq-carrier', 'native-eq-value', 'native-eq-former-record', 'native-eq-ctor-domain', 'native-eq-basis-record', 'container-expansion-state', 'container-supported-transfer', 'basis-container-state', 'native-eq-canonical', 'native-eq-companions', 'native-eq-ctor-value', 'native-eq-return', 'native-eq-parameters', 'native-eq-basis-static', 'container-static-state', 'basis-container-static', 'container-history-preservation', 'container-history-initialization', 'container-history-full-values']
selected={'accepted-recursive-full-fit':['Source_recursive_full_fit_mono','Source_recorded_full_fit_mono']}
for co in cohorts:
 cp=r/'verification/logs'/('hol-'+co+'-checkpoint.json');j=json.loads(cp.read_text());legacy='target_objects'in j
 if legacy:
  assert j['status']=='target_kernel_passed_full_audit_pending';lp=r/j['target_log'];assert sha(lp)==j['target_log_sha256'];d=Path('/tmp/conleche-field-debug')
 else:
  assert j['exit_code']==0;lp=r/'verification'/j['log'];assert sha(lp)==j['kernel_log_sha256'];d=Path('/tmp/conleche-'+co+'-debug')
 log=lp.read_text()
 for helper,h in j.get('helper_sha256',{}).items():
  p=r/helper if '/'in helper else r/'verification/logs'/helper;assert sha(p)==h
  verifiers.append({'path':str(p.relative_to(r)),'sha256':h,'checkpoint':str(cp.relative_to(r)),'checkpoint_sha256':sha(cp)})
 for n in selected.get(co,list(j['module_exports'])):
  if n in loaded:continue
  exports=j['module_exports'][n];src=r/'hol-light'/(n.lower()+'.ml');obj=d/(n.lower()+'.cmo');cmi=obj.with_suffix('.cmi')
  assert src.read_bytes()==obj.with_suffix('.ml').read_bytes()
  if legacy:
   assert sha(src)==j['target_objects'][n]['.ml'];assert sha(obj)==j['target_objects'][n]['.cmo'];assert sha(cmi)==j['target_objects'][n]['.cmi']
  else:
   assert sha(src)==j['source_sha256']['hol-light/'+src.name];assert sha(obj)==j['object_sha256'][n+'.cmo'];assert sha(cmi)==j['interface_sha256'][n+'.cmi']
  info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);assert 'Source_nested_prepared_decoder'not in info
  deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(n,set(deps)-loaded)
  actual=re.findall(r'"([A-Z][A-Z0-9_]+)"\s*,\s*\1',src.read_text());assert actual==exports,(n,actual,exports)
  for th in exports:assert re.search(r'VERIFIED\] '+th+r'\b',log),(n,th)
  entries.append({'unit':n,'source':str(src),'source_sha256':sha(src),'object':str(obj),'object_sha256':sha(obj),'interface':str(cmi),'interface_sha256':sha(cmi),'origins':[{'receipt':str(cp.relative_to(r)),'receipt_sha256':sha(cp),'kernel_log':str(lp.relative_to(r)),'kernel_log_sha256':sha(lp),'prior_interface_hash_recorded':True}],'exports':exports});loaded.add(n)
known={}
for e in entries:
 ii=subprocess.check_output(['ocamlobjinfo',e['interface']],text=True)
 known[e['unit']]=re.search(r'^\s*([0-9a-f]{32})\s+'+re.escape(e['unit'])+r'$',ii,re.M).group(1)
for e in entries:
 ii=subprocess.check_output(['ocamlobjinfo',e['object']],text=True)
 imports={name:crc for crc,name in re.findall(r'^\s*([0-9a-f]{32})\s+(\w+)$',ii,re.M)}
 for n,crc in known.items():
  if n in imports:assert imports[n]==crc,(e['unit'],n,'sealed interface CRC mismatch')
assert len(entries)==35
out={'bootstrap_checkpoint':str(boot.relative_to(r)),'bootstrap_checkpoint_sha256':sha(boot),'baseline_units':base['baseline_units'],'parent_pid':base['parent_pid'],'entries':entries,'verifiers':verifiers,'lineage_limit':'Intermediate original-name replay from exact sealed source/object/interface/log identities for all additions. The inherited Ctors bootstrap retains its recorded historical-interface limitations; this does not recover missing historical interfaces. Final fresh original-name all-source integrated rebuild/replay remains required.'}
Path('/tmp/hol-decoder-ordinary-preflight.json').write_text(json.dumps(out,indent=2)+'\n');print('PASS ordinary preflight',len(entries),'units',sum(len(e['exports'])for e in entries),'exports',flush=True)
