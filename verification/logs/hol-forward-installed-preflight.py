from pathlib import Path
import json,hashlib,re
R=Path('/work/port');B=Path('/tmp/conleche-field-debug');L=R/'verification/logs'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
old=L/'hol-forward-classification-bootstrap-checkpoint.json';prior=json.loads(old.read_text())
assert sha(B/'kernel')==prior['kernel_sha256']
assert int((B/'forward-classification-server.pid').read_text())==prior['parent_pid']
assert Path('/proc/'+str(prior['parent_pid'])).exists()
base=Path('/tmp/hol-forward-classification-baseline-units.txt');loaded=set(base.read_text().split())
assert sorted(loaded)==prior['baseline_units']
order=Path('/tmp/hol-forward-classification-target-order.txt').read_text().split()
order=[n for n in order if n not in ['Source_positivity_executed_node_support','Source_positivity_installed_nonroot_predecessor']]
assert len(order)==40,len(order)
assert not(set(order)&loaded)
receipts={}
for cp in L.glob('hol-*-checkpoint.json'):
 d=json.loads(cp.read_text());legacy=d.get('exit_code')==0 and bool(d.get('kernel_log_sha256'))
 if 'passed' not in d.get('status','') and not legacy:continue
 if legacy:
  lp=R/d['log']
  if not lp.exists():lp=R/'verification'/d['log']
  if not lp.exists()or sha(lp)!=d['kernel_log_sha256']:continue
 for a,b in [('log','log_sha256'),('target_log','target_log_sha256')]:
  if d.get(a) and d.get(b) and (not(R/d[a]).exists() or sha(R/d[a])!=d[b]):break
 else:
  for n in order:
   parts=d.get('target_objects',{}).get(n,{})
   if not parts and d.get('files'):parts={e:d['files'].get(str(B/(n.lower()+e)),{}).get('sha256')for e in ['.ml','.cmo']}
   if not parts and legacy:parts={'.ml':d.get('source_sha256',{}).get('hol-light/'+n.lower()+'.ml'),'.cmo':d.get('object_sha256',{}).get(n+'.cmo')}
   if all(parts.get(e)==sha(B/(n.lower()+e))for e in ['.ml','.cmo']):
    receipts[n]={'checkpoint':str(cp.relative_to(R)),'checkpoint_sha256':sha(cp),'objects':{e:sha(B/(n.lower()+e))for e in ['.ml','.cmo','.cmi']},'historical_interface_hash_recorded':bool(parts.get('.cmi'))}
assert set(receipts)==set(order),set(order)-set(receipts)
done=set(loaded)
for n in order:
 assert sha(R/'hol-light'/(n.lower()+'.ml'))==sha(B/(n.lower()+'.ml')),n
 import subprocess
 info=subprocess.check_output(['ocamlobjinfo',str(B/(n.lower()+'.cmo'))],text=True)
 deps=set(info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split())
 deps.update(re.findall(r'^open ([A-Z][A-Za-z0-9_]*)\s*;;',(B/(n.lower()+'.ml')).read_text(),re.M))
 assert deps<=done,(n,deps-done)
 done.add(n)
server=L/'hol-forward-installed-bootstrap-server.ml'
d={'status':'exact_sealed_preflight_passed','previous_checkpoint':str(old.relative_to(R)),'previous_checkpoint_sha256':sha(old),'previous_parent_pid':prior['parent_pid'],'kernel_sha256':sha(B/'kernel'),'baseline_units':sorted(loaded),'target_order':order,'dependency_receipts':receipts,'server_source':str(server.relative_to(R)),'server_source_sha256':sha(server),'preflight_source_sha256':sha(Path(__file__))}
d['helper_sources']={str((L/('hol-forward-installed-'+n+'.py')).relative_to(R)):sha(L/('hol-forward-installed-'+n+'.py')) for n in ['preflight','bootstrap-run','bootstrap-record']}
p=Path('/tmp/hol-forward-installed-frozen.json');assert not p.exists();p.write_text(json.dumps(d,indent=2)+'\n')
print('INSTALLED PREFLIGHT PASSED',len(order),'exact sealed units; parent',prior['parent_pid'])
