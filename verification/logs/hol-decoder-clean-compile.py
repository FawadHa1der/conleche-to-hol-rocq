from pathlib import Path
import json,subprocess,hashlib,re
b=Path('/tmp/conleche-field-debug');c=Path('/tmp/conleche-decoder-clean-resume');c.mkdir(exist_ok=True);r=Path('/work/port');plan=json.loads(Path('/tmp/hol-decoder-clean-plan.json').read_text());affected=set(plan['affected']);order=[];done=set();busy=set()
def visit(n):
 if n in done:return
 if n in busy:raise RuntimeError('cycle '+n)
 busy.add(n)
 for dep in plan['imports'][n]:
  if dep in affected:visit(dep)
 busy.remove(n);done.add(n);order.append(n)
for n in sorted(affected):visit(n)
O=subprocess.check_output(['ocamlc','-where'],text=True).strip();Z=subprocess.check_output(['ocamlfind','query','zarith'],text=True).strip();H='/usr/share/hol-light';C=subprocess.check_output(['camlp5','-where'],text=True).strip();sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();results=[]
for n in order:
 src=r/'hol-light'/(n.lower()+'.ml');target=c/src.name;target.write_bytes(src.read_bytes())
 info=subprocess.check_output(['ocamlobjinfo',str(b/(n.lower()+'.cmo'))],text=True);deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();opens=['Hol_loader','Hol_fast']+[x for x in deps if x not in ['Hol_loader','Hol_fast'] and not x.startswith('Stdlib')]
 assert 'Source_nested_prepared_decoder' not in opens
 cmd=['ocamlc','-g','-w','-a','-I',O+'/unix','-I',Z,'-I',H,'-I',str(c),'-I',str(b)]
 for x in opens:cmd+=['-open',x]
 cmd+=['-pp',f'camlp5r -I {C} pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I {H} pa_j.cmo','-c',str(target)]
 result=subprocess.run(cmd,capture_output=True,text=True)
 if result.returncode:print(n,result.stdout,result.stderr,flush=True);raise SystemExit(result.returncode)
 fresh={}
 for ext in ['.cmo','.cmi']:
  p=target.with_suffix(ext);text=subprocess.check_output(['ocamlobjinfo',str(p)],text=True);assert 'Source_nested_prepared_decoder' not in text,(n,ext);fresh[ext]={'sha256':sha(p),'objinfo':text}
 results.append({'unit':n,'source_sha256':sha(src),'command':cmd,'files':fresh})
 print('CLEAN ORIGINAL UNIT',n,'no stale draft imports',flush=True)
Path('/tmp/hol-decoder-clean-compiled.json').write_text(json.dumps(results,indent=2)+'\n');print('PASS',len(results),'clean original-name compilations')
