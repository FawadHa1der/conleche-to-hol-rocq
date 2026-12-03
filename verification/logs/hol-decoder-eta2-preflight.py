from pathlib import Path
import json,hashlib,subprocess
r=Path('/work/port');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();boot=r/'verification/logs/hol-decoder-eta-warm-checkpoint.json';baseline=json.loads(boot.read_text());loaded=set(baseline['baseline_units'])
groups=[('hol-named-builder-checkpoint.json','conleche-named-builder-debug',['Source_accepted_named_builder']),('hol-installed-builder-checkpoint.json','conleche-installed-builder-debug',['Source_named_eta_builder','Source_installed_eta_builder']),('hol-eta-syntax-checkpoint.json','conleche-eta-syntax-debug',['Source_eta_fabrication_value','Source_accepted_eta_target'])]
entries=[]
for receipt,folder,names in groups:
 p=r/'verification/logs'/receipt;j=json.loads(p.read_text());assert j['exit_code']==0
 assert sha(r/'verification'/j['log'])==j['kernel_log_sha256']
 for n in names:
  src=r/'hol-light'/(n.lower()+'.ml');obj=Path('/tmp')/folder/(n.lower()+'.cmo');interface=obj.with_suffix('.cmi');assert src.read_bytes()==obj.with_suffix('.ml').read_bytes();assert sha(src)==j['source_sha256']['hol-light/'+src.name];assert sha(obj)==j['object_sha256'][n+'.cmo'];assert sha(interface)==j['interface_sha256'][n+'.cmi'];assert n not in loaded
  info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);assert 'Source_nested_prepared_decoder'not in info;assert 'Source_nested_prepared_decoder'not in subprocess.check_output(['ocamlobjinfo',str(interface)],text=True)
  deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(n,set(deps)-loaded)
  entries.append({'unit':n,'source':str(src),'source_sha256':sha(src),'object':str(obj),'object_sha256':sha(obj),'interface':str(interface),'interface_sha256':sha(interface),'receipt':str(p.relative_to(r)),'receipt_sha256':sha(p),'exports':j['module_exports'][n]});loaded.add(n)
out={'bootstrap_checkpoint':str(boot.relative_to(r)),'bootstrap_checkpoint_sha256':sha(boot),'baseline_units':baseline['baseline_units'],'parent_pid':baseline['parent_pid'],'entries':entries}
Path('/tmp/hol-decoder-eta2-preflight.json').write_text(json.dumps(out,indent=2)+'\n');print('PASS preflight',len(entries),'units',sum(len(x['exports'])for x in entries),'checked exports',flush=True)
