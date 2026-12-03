from pathlib import Path
import json,subprocess,hashlib,re
r=Path('/work/port');b=Path('/tmp/conleche-field-debug');clean=Path('/tmp/conleche-decoder-clean-resume');d=Path('/tmp/conleche-stored-iota-red-claim-debug');d.mkdir(exist_ok=True)
names=['Source_stored_iota_red_claim']
O=subprocess.check_output(['ocamlc','-where'],text=True).strip();Z=subprocess.check_output(['ocamlfind','query','zarith'],text=True).strip();H='/usr/share/hol-light';C=subprocess.check_output(['camlp5','-where'],text=True).strip();sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();entries=[]
for n in names:
 src=r/'hol-light'/(n.lower()+'.ml');dst=d/src.name;dst.write_bytes(src.read_bytes())
 cmd=['ocamlc','-g','-w','-a','-I',O+'/unix','-I',Z,'-I',H,'-I',str(d),'-I','/tmp/conleche-executed-stored-iota-debug','-I','/tmp/conleche-accepted-iota-shape-debug','-I','/tmp/conleche-eta-build-preservation-debug','-I','/tmp/conleche-prepare-construction-debug','-I','/tmp/conleche-plain-prefix-debug','-I','/tmp/conleche-case3-decoder-debug','-I','/tmp/conleche-accepted-case3-debug','-I','/tmp/conleche-executed-nonpoint-iota-debug','-I','/tmp/conleche-prepared-nested-iota-debug','-I','/tmp/conleche-single-nullary-decoder-debug','-I','/tmp/conleche-k-capability-debug','-I','/tmp/conleche-k-runtime-support-debug','-I','/tmp/conleche-stored-k-decoder-debug','-I','/tmp/conleche-selected-k-iota-debug','-I','/tmp/conleche-former-sort-guard-debug','-I','/tmp/conleche-sort-capability-debug','-I','/tmp/conleche-nonprop-runtime-debug','-I','/tmp/conleche-nonprop-metadata-debug','-I','/tmp/conleche-accepted-nonprop-major-debug','-I','/tmp/conleche-prepared-nonpoint-decoder-debug','-I','/tmp/conleche-stored-nonpoint-decoder-debug','-I','/tmp/conleche-selected-nonpoint-iota-debug','-I','/tmp/conleche-nonprop-metadata-debug','-I','/tmp/conleche-nonprop-runtime-debug','-I','/tmp/conleche-sort-capability-debug','-I','/tmp/conleche-k-runtime-support-debug','-I','/tmp/conleche-k-capability-debug','-I','/tmp/conleche-single-nullary-decoder-debug','-I','/tmp/conleche-major-dispatch-debug','-I','/tmp/conleche-eta-build-sound-debug','-I','/tmp/conleche-eta-build-family-debug','-I','/tmp/conleche-eta-execution-debug','-I','/tmp/conleche-eta-syntax-debug','-I','/tmp/conleche-installed-builder-debug','-I','/tmp/conleche-named-builder-debug','-I','/tmp/conleche-nonrecursive-builder-debug','-I','/tmp/conleche-contextual-builder-debug','-I','/tmp/conleche-eta-parameters-debug','-I','/tmp/conleche-eta-builders-debug','-I',str(clean),'-I',str(b),'-open','Hol_loader','-open','Hol_fast']
 cmd+=['-pp',f'camlp5r -I {C} pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I {H} pa_j.cmo','-c',str(dst)]
 p=subprocess.run(cmd,capture_output=True,text=True)
 if p.returncode:print(n,p.stdout,p.stderr,flush=True);raise SystemExit(p.returncode)
 files={}
 for ext in ['.cmo','.cmi']:
  obj=dst.with_suffix(ext);info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);assert 'Source_nested_prepared_decoder'not in info
  files[ext]={'sha256':sha(obj),'objinfo':info}
 entries.append({'unit':n,'source_sha256':sha(src),'command':cmd,'files':files})
 print('COMPILED',n,flush=True)
Path('/tmp/hol-stored-iota-red-claim-compiled.json').write_text(json.dumps(entries,indent=2)+'\n')
