from pathlib import Path
import json,hashlib,re,datetime,sys
R=Path('/work/port');L=R/'verification/logs';B=Path('/tmp/conleche-field-debug');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
label=sys.argv[1];log=L/sys.argv[2];mods=sys.argv[3:];s=log.read_text();assert '[FORWARD FOREST PASS]'in s
assert not any(x in s for x in ['[FORWARD FOREST FAIL]','GUARD STOP','Traceback','Exception:'])
order=Path('/tmp/hol-forward-forest-target-order.txt').read_text().split();assert set(mods)<=set(order),(order,mods)
extra=set(order)-set(mods);receipts={}
for cp in L.glob('hol-*-checkpoint.json'):
 d0=json.loads(cp.read_text())
 legacy = d0.get('exit_code') == 0 and bool(d0.get('kernel_log_sha256'))
 if 'passed' not in d0.get('status','') and not legacy:continue
 if legacy:
  lp=R/d0['log']
  if not lp.exists():lp=R/'verification'/d0['log']
  if not lp.exists() or sha(lp)!=d0['kernel_log_sha256']:continue
 if d0.get('log') and d0.get('log_sha256'):
  lp=R/d0['log']
  if not lp.exists() or sha(lp)!=d0['log_sha256']:continue
 if d0.get('target_log') and d0.get('target_log_sha256'):
  lp=R/d0['target_log']
  if not lp.exists() or sha(lp)!=d0['target_log_sha256']:continue
 for n in extra:
  parts=d0.get('target_objects',{}).get(n,{})
  if not parts and d0.get('files'):
   parts={e:d0['files'].get(str(B/(n.lower()+e)),{}).get('sha256') for e in ['.ml','.cmo']}
  if not parts and legacy:
   parts={'.ml':d0.get('source_sha256',{}).get('hol-light/'+n.lower()+'.ml'),
    '.cmo':d0.get('object_sha256',{}).get(n+'.cmo'),'.cmi':d0.get('interface_sha256',{}).get(n+'.cmi')}
  if all(parts.get(e)==sha(B/(n.lower()+e)) for e in ['.ml','.cmo']) and (not parts.get('.cmi') or parts['.cmi']==sha(B/(n.lower()+'.cmi'))):
   receipts[n]={'checkpoint':str(cp.relative_to(R)),'checkpoint_sha256':sha(cp),'objects':parts,'historical_interface_hash_recorded':bool(parts.get('.cmi'))}
assert set(receipts)==extra,(extra-set(receipts))
for n in order:assert sha(R/'hol-light'/(n.lower()+'.ml'))==sha(B/(n.lower()+'.ml'))
assert all(sha(Path(p))==h for p,h in json.loads(Path('/tmp/hol-forward-forest-target-hashes.json').read_text()).items())
exports={}
for n in mods:
 p=R/'hol-light'/(n.lower()+'.ml');t=p.read_text();assert sha(p)==sha(B/p.name),n
 exports[n]=re.findall(r'"(SOURCE_[A-Z0-9_]+)",\1',t);assert exports[n]
 for e in exports[n]:assert re.search(r'\[SOURCE [^\n]* VERIFIED\] '+e+r'\n',s),e
 assert 'hyp th<>[] || frees(concl th)<>[]'in t
compilelog=L/('hol-'+label+'-compile.log');assert not compilelog.exists();compilelog.write_bytes((L/'hol-inductive-resume-compile.log').read_bytes())
base=L/'hol-forward-forest-bootstrap-checkpoint.json'
d={'receipt_writer_sha256':sha(Path(__file__)),'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'target_kernel_passed_full_audit_pending','modules':mods,'module_exports':exports,'new_module_count':len(mods),'new_theorem_count':sum(map(len,exports.values())),'target_order':order,'dependency_receipts':receipts,'source_sha256':{str((R/'hol-light'/(n.lower()+'.ml')).relative_to(R)):sha(R/'hol-light'/(n.lower()+'.ml')) for n in mods},'target_objects':{n:{e:sha(B/(n.lower()+e)) for e in ['.ml','.cmo','.cmi']} for n in order},'bootstrap_manifest':str(base.relative_to(R)),'bootstrap_manifest_sha256':sha(base),'target_log':str(log.relative_to(R)),'target_log_sha256':sha(log),'compile_log':str(compilelog.relative_to(R)),'compile_log_sha256':sha(compilelog),'scope':'Closed source-operation and semantic correspondence lemmas for exact class occurrences, caller tags and restorations. Executed comparisons and semantic compatibility are retained separately. The concrete relational fifth graph law and full integrated clean original-source registration/replay remain pending.'}
p=L/('hol-'+label+'-checkpoint.json');assert not p.exists();p.write_text(json.dumps(d,indent=2)+'\n');print('SEALED',len(mods),'modules',sum(map(len,exports.values())),'exports')
