from pathlib import Path
import json,hashlib,re,subprocess,shutil,datetime
R=Path('/work/port');B=Path('/tmp/conleche-field-debug');L=R/'verification/logs'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
base=set(Path('/tmp/hol-forward-forest-baseline-units.txt').read_text().split())
records={}
for cp in L.glob('hol-*-checkpoint.json'):
 try:d=json.loads(cp.read_text())
 except Exception:continue
 if not ('passed' in d.get('status','') or (d.get('exit_code')==0 and (d.get('kernel_log_sha256') or d.get('target_log_sha256')))):continue
 logpairs=[('log','kernel_log_sha256'),('log','log_sha256'),('target_log','target_log_sha256')]
 valid=True
 for pk,hk in logpairs:
  if d.get(pk) and d.get(hk):
   lp=R/d[pk]
   if not lp.exists():lp=R/'verification'/d[pk]
   if not lp.exists() or sha(lp)!=d[hk]:valid=False
 if not valid:continue
 fresh={x['unit']:x for x in d.get('fresh_compilations',[]) if 'unit' in x}
 units=set(d.get('target_objects',{}))|set(fresh)|{k[:-4] for k in d.get('object_sha256',{}) if k.endswith('.cmo')}
 for n in units:
  h=d.get('target_objects',{}).get(n,{})
  if not h:h={'.ml':d.get('source_sha256',{}).get('hol-light/'+n.lower()+'.ml'),'.cmo':d.get('object_sha256',{}).get(n+'.cmo'),'.cmi':d.get('interface_sha256',{}).get(n+'.cmi')}
  if not all(h.get(e) for e in ['.ml','.cmo']):continue
  p=B/n.lower()
  if n in fresh:
   cmd=fresh[n]['command'];p=Path(cmd[-1]).with_suffix('')
  records.setdefault(n,[]).append((cp,h,p))
seen=set();order=[];evidence={}
def pick(n):
 for cp,h,p in records.get(n,[]):
  paths={e:Path(str(p)+e) for e in ['.ml','.cmo','.cmi']}
  if all(x.exists() and (not h.get(e) or sha(x)==h[e]) for e,x in paths.items()) and sha(R/'hol-light'/(n.lower()+'.ml'))==h['.ml']:
   return cp,dict(h),paths
 raise RuntimeError('no exact sealed source/object/interface origin for '+n)
def walk(n):
 if n in base or n in seen:return
 seen.add(n)
 cp,h,paths=pick(n)
 info=subprocess.check_output(['ocamlobjinfo',str(paths['.cmo'])],text=True)
 assert 'Unit name: '+n+'\n' in info
 cmiinfo=subprocess.check_output(['ocamlobjinfo',str(paths['.cmi'])],text=True)
 cmocrc=re.search(r'^\s+([0-9a-f]{32})\s+'+re.escape(n)+r'$',info,re.M)
 cmicrc=re.search(r'^\s+([0-9a-f]{32})\s+'+re.escape(n)+r'$',cmiinfo,re.M)
 assert cmocrc and cmicrc and cmocrc.group(1)==cmicrc.group(1),('CMI/CMO mismatch',n)
 historical_cmi=bool(h.get('.cmi'))
 if not historical_cmi:h['.cmi']=sha(paths['.cmi'])
 part=info.split('Required globals:')[1].split('Uses unsafe features:')[0]
 deps=re.findall(r'^\s+([A-Za-z][A-Za-z0-9_]*)\s*$',part,re.M)
 deps+=re.findall(r'^open ([A-Za-z][A-Za-z0-9_]*);;',paths['.ml'].read_text(),re.M)
 for dep in dict.fromkeys(deps):walk(dep)
 order.append(n);evidence[n]={'historical_interface_hash_recorded':historical_cmi,'object_interface_crc':cmocrc.group(1),'checkpoint':str(cp.relative_to(R)),'checkpoint_sha256':sha(cp),'files':{e:{'origin':str(paths[e]),'sha256':h[e]}for e in paths}}
 for e,src in paths.items():
  dst=B/(n.lower()+e)
  if dst.exists():assert sha(dst)==h[e],('destination mismatch',str(dst))
  else:shutil.copyfile(src,dst)
target=R/'hol-light/source_fitted_candidate_call_record.ml'
for n in re.findall(r'^open ([A-Za-z][A-Za-z0-9_]*);;',target.read_text(),re.M):walk(n)
out=L/'hol-fitted-candidate-call-imports.json';assert not out.exists()
out.write_text(json.dumps({'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'exact_sealed_imports_verified_not_new_proof','baseline':'verification/logs/hol-forward-forest-bootstrap-checkpoint.json','baseline_sha256':sha(L/'hol-forward-forest-bootstrap-checkpoint.json'),'order':order,'evidence':evidence},indent=2)+'\n')
print('VERIFIED AND COPIED',len(order),'sealed units');print('\n'.join(order));print('MANIFEST',sha(out))
