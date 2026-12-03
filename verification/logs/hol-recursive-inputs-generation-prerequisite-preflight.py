from pathlib import Path
import json,hashlib,re,subprocess
r=Path('/work/port');l=r/'verification/logs';b=Path('/tmp/conleche-field-debug');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
cp=l/'hol-exact-generation-inputs-checkpoint.json';j=json.loads(cp.read_text());assert j['exit_code']==0
lp=r/'verification'/j['log'];assert sha(lp)==j['kernel_log_sha256'];log=lp.read_text()
boot=l/'hol-decoder-ctor-complete-warm-checkpoint.json';base=json.loads(boot.read_text());assert sha(boot)=='1b1b38d9cd19ca072dc66d542bfa8dbb50e48215660f6f22506650197e609283';loaded=set(base['baseline_units']);entries=[];known={}
for n in ['Source_exact_generation_inputs']:
 src=r/'hol-light'/(n.lower()+'.ml');obj=b/(n.lower()+'.cmo');ci=obj.with_suffix('.cmi');assert src.read_bytes()==obj.with_suffix('.ml').read_bytes();assert sha(src)==j['runtime_source_sha256']['hol-light/'+src.name];assert sha(obj)==j['runtime_object_sha256'][n+'.cmo']
 info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);ii=subprocess.check_output(['ocamlobjinfo',str(ci)],text=True);crc=re.search(r'^\s*([0-9a-f]{32})\s+'+re.escape(n)+r'$',ii,re.M).group(1);imports={name:crc for crc,name in re.findall(r'^\s*([0-9a-f]{32})\s+(\w+)$',info,re.M)};assert imports[n]==crc;known[n]=crc
 assert 'Uses unsafe features: no' in info and 'Source_nested_prepared_decoder' not in info
 deps=set(info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split());assert deps<=loaded,(n,deps-loaded)
 ex=re.findall(r'"([A-Z][A-Z0-9_]+)"\s*,\s*\1',src.read_text());assert ex
 if n in j['module_exports']:assert ex==j['module_exports'][n]
 for th in ex:assert re.search(r'VERIFIED\] '+re.escape(th)+r'\b',log)
 entries.append({'unit':n,'source':str(src),'source_sha256':sha(src),'object':str(obj),'object_sha256':sha(obj),'interface':str(ci),'interface_sha256':sha(ci),'sealed_object_self_crc':crc,'exports':ex});loaded.add(n)
for e in base['source_receipts']:
 ci=Path(e['interface']);assert sha(ci)==e['interface_sha256'];ii=subprocess.check_output(['ocamlobjinfo',str(ci)],text=True)
 known[e['unit']]=re.search(r'^\s*([0-9a-f]{32})\s+'+re.escape(e['unit'])+r'$',ii,re.M).group(1)
for e in entries:
 info=subprocess.check_output(['ocamlobjinfo',e['object']],text=True);imports={name:crc for crc,name in re.findall(r'^\s*([0-9a-f]{32})\s+(\w+)$',info,re.M)}
 for n,c in known.items():
  if n in imports:assert imports[n]==c,(e['unit'],n,'cross-interface mismatch')
out={'origin_receipt':str(cp.relative_to(r)),'origin_receipt_sha256':sha(cp),'origin_log':str(lp.relative_to(r)),'origin_log_sha256':sha(lp),'bootstrap':str(boot.relative_to(r)),'bootstrap_sha256':sha(boot),'entries':entries,'limitation':'Original receipt pins sources and sealed CMO objects, but not historical CMI SHA256. Current CMI digest is authenticated against each sealed CMO self-import CRC and the exact native warm and one-unit imports. No original receipt or warm parent is modified.'}
p=l/'hol-recursive-inputs-generation-prerequisite-preflight.json';p.write_text(json.dumps(out,indent=2)+'\n');print('PASS',len(entries),'sealed prerequisites',sum(len(e['exports'])for e in entries),'exports',sha(p))
