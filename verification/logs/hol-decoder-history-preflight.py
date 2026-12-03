from pathlib import Path
import json,hashlib,subprocess,re
r=Path('/work/port');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();boot=r/'verification/logs/hol-decoder-iota-warm-checkpoint.json';baseline=json.loads(boot.read_text());loaded=set(baseline['baseline_units']);entries=[];receipts={};all_objects=[];passed_logs=[];verifiers=[]
for cohort in ['retained-rule-result','primitive-iota-entry','accepted-iota-shape']:
 cp=r/'verification/logs'/('hol-'+cohort+'-checkpoint.json');cj=json.loads(cp.read_text());assert cj['exit_code']==0
 log=r/'verification'/cj['log'];assert sha(log)==cj['kernel_log_sha256'];passed_logs.append(log.read_text());receipts[str(cp.relative_to(r))]=cj
 runner=r/'verification/logs'/('hol-'+cohort+'-run.py');assert sha(runner)==cj['helper_sha256'][runner.name]
 prefix=runner.read_text().split("log=b/'decoder-iota-debug.log';",1)[0];assert 'decoder-iota-queue'not in prefix
 ns={};exec(compile(prefix,str(runner),'exec'),ns)
 verifiers.append({'path':str(runner.relative_to(r)),'sha256':sha(runner),'checkpoint':str(cp.relative_to(r)),'checkpoint_sha256':sha(cp)})
 for pr in ns['prerequisites']:
  pp=r/pr['checkpoint'];assert sha(pp)==pr.get('checkpoint_sha256',pr.get('sha256'));receipts[str(pp.relative_to(r))]=json.loads(pp.read_text())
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
  if j.get('source_sha256',{}).get('hol-light/'+src.name)==sha(src) and j.get('object_sha256',{}).get(n+'.cmo')==sha(obj):
   assert j['interface_sha256'][n+'.cmi']==sha(interface),(n,'interface')
   lp=r/'verification'/j['log'];assert sha(lp)==j['kernel_log_sha256']
   matches.append({'receipt':name,'receipt_sha256':sha(r/name),'kernel_log':str(lp.relative_to(r)),'kernel_log_sha256':sha(lp),'prior_interface_hash_recorded':True})
 assert matches,(n,'no sealed source/object/interface origin')
 exports=re.findall(r'"([A-Z][A-Z0-9_]+)"\s*,\s*\1',src.read_text());assert exports,(n,'no exports')
 for th in exports:assert any('VERIFIED] '+th in s for s in passed_logs),(n,th)
 entries.append({'unit':n,'source':str(src),'source_sha256':sha(src),'object':str(obj),'object_sha256':sha(obj),'interface':str(interface),'interface_sha256':sha(interface),'origins':matches,'exports':exports});loaded.add(n)
out={'bootstrap_checkpoint':str(boot.relative_to(r)),'bootstrap_checkpoint_sha256':sha(boot),'baseline_units':baseline['baseline_units'],'parent_pid':baseline['parent_pid'],'entries':entries,'verifiers':verifiers,'lineage_limit':'Intermediate original-name replay from exact sealed source/object/interface/log identities for all new additions. The inherited Iota bootstrap retains its recorded historical-interface limitations; this does not recover missing historical interfaces. Final fresh original-name all-source integrated rebuild/replay is still required.'}
Path('/tmp/hol-decoder-history-preflight.json').write_text(json.dumps(out,indent=2)+'\n');print('PASS history preflight',len(entries),'units',sum(len(e['exports'])for e in entries),'exports',flush=True)
