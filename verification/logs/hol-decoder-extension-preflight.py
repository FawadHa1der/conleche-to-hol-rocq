from pathlib import Path
import json,hashlib,re,subprocess
r=Path('/work/port');b=Path('/tmp/conleche-field-debug');clean=Path('/tmp/conleche-decoder-clean-resume');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();plan=json.loads(Path('/tmp/hol-decoder-clean-plan.json').read_text());common=json.loads(Path('/tmp/hol-resume-common-frozen.json').read_text());compiled=json.loads(Path('/tmp/hol-decoder-clean-compiled.json').read_text());fresh={x['unit']:x for x in compiled};desired=set(plan['desired'])-{'Source_selected_nested_iota'};loaded=set(common['linked_units'])|set(common['common_units']);known={}
def scan(obj,origin,parent=''):
 if isinstance(obj,dict):
  for k,v in obj.items():
   if isinstance(v,str)and len(v)==64 and all(x in '0123456789abcdef'for x in v):
    nm=(parent+k if k in ['.ml','.cmo']else Path(k).name).lower()
    if nm.endswith(('.ml','.cmo')):known.setdefault(nm,{}).setdefault(v,[]).append(origin)
   scan(v,origin,k)
 elif isinstance(obj,list):
  for v in obj:scan(v,origin)
for p in (r/'verification/logs').glob('*checkpoint.json'):
 try:scan(json.loads(p.read_text()),str(p.relative_to(r)))
 except(ValueError,UnicodeDecodeError):pass
scan(json.loads((r/'verification/RESULTS.json').read_text()),'verification/RESULTS.json')
files={};missing=[];outside=[];ordered=[];done=set(loaded);busy=set()
def visit(n):
 if n in done:return
 if n in busy:raise RuntimeError('cycle '+n)
 if n not in desired:outside.append(n);return
 busy.add(n);base=clean if n in fresh else b;src=base/(n.lower()+'.ml');obj=src.with_suffix('.cmo');info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True)
 assert 'Source_nested_prepared_decoder' not in info,n
 deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split()+re.findall(r'^open ([A-Z][A-Za-z0-9_]*)\s*;;',src.read_text(),re.M)
 for dep in deps:visit(dep)
 for p in [src,obj]:
  h=sha(p);receipts=known.get(p.name,{}).get(h,[])
  if not receipts and not(n in fresh and p.suffix=='.cmo'):missing.append((n,p.suffix,h))
  files[str(p)]={'sha256':h,'evidence':receipts,'kind':'clean source recompilation'if n in fresh else 'sealed object reuse'}
 assert src.read_bytes()==(r/'hol-light'/src.name).read_bytes(),n
 busy.remove(n);done.add(n);ordered.append(n)
for n in sorted(desired):visit(n)
d={'common_frozen_sha256':sha(Path('/tmp/hol-resume-common-frozen.json')),'order':ordered,'files':files,'fresh':compiled,'missing':missing,'outside':sorted(set(outside))}
Path('/tmp/hol-decoder-extension-preflight.json').write_text(json.dumps(d,indent=2)+'\n');print('extension',len(ordered),'fresh',len(fresh)-1,'missing',missing,'outside',d['outside'])
