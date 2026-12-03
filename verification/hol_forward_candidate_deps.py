from pathlib import Path
import subprocess,sys,json,hashlib,re
B=Path('/tmp/conleche-field-debug')
loaded=set(Path('/tmp/hol-forward-candidate-baseline-units.txt').read_text().split())
loaded.update(re.findall(r"compilation unit `([^']+)'",subprocess.check_output(['ocamlobjinfo',str(B/'kernel')],text=True)))
done=set(loaded);visiting=set();ordered=[]
def visit(n):
 if n in done:return
 if n in visiting:raise RuntimeError('cycle '+n)
 p=B/(n.lower()+'.cmo')
 if not p.exists():raise RuntimeError('missing '+n)
 visiting.add(n)
 info=subprocess.check_output(['ocamlobjinfo',str(p)],text=True)
 deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split()
 deps+=re.findall(r'^open ([A-Z][A-Za-z0-9_]*)\s*;;',p.with_suffix('.ml').read_text(),re.M)
 for d in deps:visit(d)
 visiting.remove(n);done.add(n);ordered.append(n)
for n in sys.argv[1:]:visit(n)
print(' '.join(ordered))
Path('/tmp/hol-forward-candidate-target-order.txt').write_text(' '.join(ordered))
Path('/tmp/hol-forward-candidate-target-hashes.json').write_text(json.dumps({str(B/(n.lower()+ext)):hashlib.sha256((B/(n.lower()+ext)).read_bytes()).hexdigest() for n in ordered for ext in ['.ml','.cmo','.cmi']},indent=2))
