from pathlib import Path
import json,hashlib,subprocess,re
r=Path('/work/port');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();boot=r/'verification/logs/hol-decoder-stage-warm-checkpoint.json';baseline=json.loads(boot.read_text());loaded=set(baseline['baseline_units']);entries=[];verifiers=[]
for cohort in ['eta-build-preservation','history-iota-services','bare-runtime-shape','history-fresh','history-graph-model','history-bare-state','history-graph-state','installed-history-record']:
 cp=r/'verification/logs'/('hol-'+cohort+'-checkpoint.json');j=json.loads(cp.read_text());assert j['exit_code']==0
 lp=r/'verification'/j['log'];assert sha(lp)==j['kernel_log_sha256'];log=lp.read_text();d=Path('/tmp/conleche-'+cohort+'-debug')
 for helper,h in j.get('helper_sha256',{}).items():
  p=r/helper if '/' in helper else r/'verification/logs'/helper;assert sha(p)==h
  verifiers.append({'path':str(p.relative_to(r)),'sha256':h,'checkpoint':str(cp.relative_to(r)),'checkpoint_sha256':sha(cp)})
 for n,exports in j['module_exports'].items():
  if n in loaded:continue
  src=r/'hol-light'/(n.lower()+'.ml');obj=d/(n.lower()+'.cmo');interface=obj.with_suffix('.cmi')
  assert src.read_bytes()==obj.with_suffix('.ml').read_bytes()
  assert sha(src)==j['source_sha256']['hol-light/'+src.name]
  assert sha(obj)==j['object_sha256'][n+'.cmo'];assert sha(interface)==j['interface_sha256'][n+'.cmi']
  info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);assert 'Source_nested_prepared_decoder'not in info
  deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(n,set(deps)-loaded)
  actual=re.findall(r'"([A-Z][A-Z0-9_]+)"\s*,\s*\1',src.read_text());assert actual==exports,(n,actual,exports)
  for th in exports:assert re.search(r'VERIFIED\] '+th+r'\b',log),(n,th)
  origins=[{'receipt':str(cp.relative_to(r)),'receipt_sha256':sha(cp),'kernel_log':str(lp.relative_to(r)),'kernel_log_sha256':sha(lp),'prior_interface_hash_recorded':True}]
  entries.append({'unit':n,'source':str(src),'source_sha256':sha(src),'object':str(obj),'object_sha256':sha(obj),'interface':str(interface),'interface_sha256':sha(interface),'origins':origins,'exports':exports});loaded.add(n)
out={'bootstrap_checkpoint':str(boot.relative_to(r)),'bootstrap_checkpoint_sha256':sha(boot),'baseline_units':baseline['baseline_units'],'parent_pid':baseline['parent_pid'],'entries':entries,'verifiers':verifiers,'lineage_limit':'Intermediate original-name replay from exact sealed source/object/interface/log identities for all additions. The inherited Stage bootstrap retains its recorded historical-interface limitations; this does not recover missing historical interfaces. Final fresh original-name all-source integrated rebuild/replay remains required.'}
Path('/tmp/hol-decoder-construction-preflight.json').write_text(json.dumps(out,indent=2)+'\n');print('PASS construction preflight',len(entries),'units',sum(len(e['exports'])for e in entries),'exports',flush=True)
