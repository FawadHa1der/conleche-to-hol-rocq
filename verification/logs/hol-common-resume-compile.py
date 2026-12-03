from pathlib import Path
import json,subprocess,hashlib,re
b=Path('/tmp/conleche-field-debug'); c=Path('/tmp/conleche-resume-common-clean');c.mkdir(exist_ok=True);r=Path('/work/port');p=Path('/tmp/hol-resume-common-preflight.json');d=json.loads(p.read_text());missing={n for n,ext,h in d['missing']};out=[]
for n in missing:
 (c/(n.lower()+'.cmi')).write_bytes((b/(n.lower()+'.cmi')).read_bytes())
O=subprocess.check_output(['ocamlc','-where'],text=True).strip();Z=subprocess.check_output(['ocamlfind','query','zarith'],text=True).strip();H='/usr/share/hol-light';C=subprocess.check_output(['camlp5','-where'],text=True).strip();sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for n in d['common_units']:
 if n not in missing:continue
 src=b/(n.lower()+'.ml'); target=c/src.name; target.write_bytes(src.read_bytes());assert target.read_bytes()==(r/'hol-light'/src.name).read_bytes()
 info=subprocess.check_output(['ocamlobjinfo',str(src.with_suffix('.cmo'))],text=True)
 deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();opens=['Hol_loader','Hol_fast']+[x for x in deps if x not in ['Hol_loader','Hol_fast'] and not x.startswith('Stdlib')]
 cmd=['ocamlc','-g','-w','-a','-I',O+'/unix','-I',Z,'-I',H,'-I',str(c),'-I',str(b)]
 for x in opens:cmd+=['-open',x]
 cmd+=['-pp',f'camlp5r -I {C} pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I {H} pa_j.cmo','-c',str(target)]
 infer=subprocess.run(cmd[:-2]+['-i',str(target)],capture_output=True,text=True)
 if infer.returncode:print(n,infer.stderr);raise SystemExit(infer.returncode)
 target.with_suffix('.mli').write_text(infer.stdout)
 expected_interface=sha(target.with_suffix('.cmi'))
 proc=subprocess.run(cmd,capture_output=True,text=True)
 assert sha(target.with_suffix('.cmi'))==expected_interface,n
 if proc.returncode:print(n,proc.stdout,proc.stderr,flush=True);raise SystemExit(proc.returncode)
 oldinfo=subprocess.check_output(['ocamlobjinfo',str(b/(n.lower()+'.cmi'))],text=True);newinfo=subprocess.check_output(['ocamlobjinfo',str(c/(n.lower()+'.cmi'))],text=True)
 selfcrc=lambda s:re.search(r'^\s*([0-9a-f]{32})\s+'+n+r'$',s,re.M).group(1)
 out.append({'unit':n,'source_sha256':sha(target),'source_evidence':d['files'][str(src)]['evidence'],'object_sha256':sha(target.with_suffix('.cmo')),'interface_sha256':sha(target.with_suffix('.cmi')),'old_interface_crc':selfcrc(oldinfo),'new_interface_crc':selfcrc(newinfo),'inferred_interface_sha256':sha(target.with_suffix('.mli')),'command':cmd})
 print('REBUILT',n,'same interface',selfcrc(oldinfo)==selfcrc(newinfo),flush=True)
Path('/tmp/hol-resume-common-rebuilt.json').write_text(json.dumps(out,indent=2)+'\n')
print('PASS',len(out),'exact sources rebuilt')
