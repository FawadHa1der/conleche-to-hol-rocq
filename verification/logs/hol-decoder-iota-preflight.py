from pathlib import Path
import json,hashlib,subprocess,re
r=Path('/work/port');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();boot=r/'verification/logs/hol-decoder-eta2-warm-checkpoint.json';baseline=json.loads(boot.read_text());loaded=set(baseline['baseline_units']);entries=[];receipts={};all_objects=[];passed_logs=[];verifiers=[]
for cohort in ['executed-nested-iota','plain-prefix']:
 cp=r/'verification/logs'/('hol-'+cohort+'-checkpoint.json');cj=json.loads(cp.read_text());assert cj['exit_code']==0
 log=r/'verification'/cj['log'];assert sha(log)==cj['kernel_log_sha256'];passed_logs.append(log.read_text());receipts[str(cp.relative_to(r))]=cj
 runner=r/'verification/logs'/('hol-'+cohort+'-run.py');assert sha(runner)==cj['helper_sha256'][runner.name]
 prefix=runner.read_text().split("log=b/'decoder-eta2-debug.log';",1)[0];ns={};exec(compile(prefix,str(runner),'exec'),ns)
 verifiers.append({'path':str(runner.relative_to(r)),'sha256':sha(runner),'checkpoint':str(cp.relative_to(r)),'checkpoint_sha256':sha(cp)})
 for pr in ns['prerequisites']:
  pp=r/pr['checkpoint'];assert sha(pp)==pr['sha256'];receipts[str(pp.relative_to(r))]=json.loads(pp.read_text())
 for e in ns['entries']:
  n=e['unit'];assert e['source_sha256']==cj['source_sha256']['hol-light/'+n.lower()+'.ml'];assert e['files']['.cmo']['sha256']==cj['object_sha256'][n+'.cmo'];assert e['files']['.cmi']['sha256']==cj['interface_sha256'][n+'.cmi']
 all_objects+=ns['objects']
for op in all_objects:
 obj=Path(op);info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);n=info.split('Unit name: ')[1].splitlines()[0]
 if n in loaded:continue
 src=r/'hol-light'/(n.lower()+'.ml');interface=obj.with_suffix('.cmi');assert src.read_bytes()==obj.with_suffix('.ml').read_bytes();assert 'Source_nested_prepared_decoder'not in info
 deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(n,set(deps)-loaded)
 matches=[]
 for name,j in receipts.items():
  ss=j.get('source_sha256',{}).get('hol-light/'+src.name) or j.get('runtime_source_sha256',{}).get('hol-light/'+src.name) or j.get('target_objects',{}).get(n,{}).get('.ml')
  oo=j.get('object_sha256',{}).get(n+'.cmo') or j.get('runtime_object_sha256',{}).get(n+'.cmo') or j.get('target_objects',{}).get(n,{}).get('.cmo')
  if ss==sha(src) and oo==sha(obj):
   ih=j.get('interface_sha256',{}).get(n+'.cmi') or j.get('target_objects',{}).get(n,{}).get('.cmi')
   if ih is not None:assert ih==sha(interface),(n,'interface')
   matches.append({'receipt':name,'receipt_sha256':sha(r/name),'prior_interface_hash_recorded':ih is not None})
 assert matches,(n,'no sealed source/object origin')
 exports=re.findall(r'"([A-Z][A-Z0-9_]+)"\s*,\s*\1',src.read_text());assert exports,(n,'no exports')
 for th in exports:assert any('VERIFIED] '+th in s for s in passed_logs),(n,th)
 entries.append({'unit':n,'source':str(src),'source_sha256':sha(src),'object':str(obj),'object_sha256':sha(obj),'interface':str(interface),'interface_sha256':sha(interface),'origins':matches,'exports':exports});loaded.add(n)
out={'bootstrap_checkpoint':str(boot.relative_to(r)),'bootstrap_checkpoint_sha256':sha(boot),'baseline_units':baseline['baseline_units'],'parent_pid':baseline['parent_pid'],'entries':entries,'verifiers':verifiers,'lineage_limit':'Intermediate original-name replay from exact sealed source/object identities. Where a historical receipt lacks an interface hash, the current interface identity is recorded without claiming recovery of the historical interface. Final fresh original-name all-source integrated rebuild/replay is still required.'}
Path('/tmp/hol-decoder-iota-preflight.json').write_text(json.dumps(out,indent=2)+'\n');print('PASS iota preflight',len(entries),'units',sum(len(e['exports'])for e in entries),'exports',flush=True)
