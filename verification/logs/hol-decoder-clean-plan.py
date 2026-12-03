from pathlib import Path
import json,re,subprocess,hashlib
b=Path('/tmp/conleche-field-debug');r=Path('/work/port');j=json.loads((r/'verification/logs/hol-decoder-bootstrap-checkpoint.json').read_text());common=json.loads(Path('/tmp/hol-resume-common-frozen.json').read_text()); linked=set(common['linked_units']);loaded=linked|set(common['common_units']);desired=set(j['baseline_units'])|set(Path('/tmp/hol-decoder-target-order.txt').read_text().split());desired={n for n in desired if n not in loaded and not n.endswith('_debug_server') and (b/(n.lower()+'.cmo')).exists()};infos={n:subprocess.check_output(['ocamlobjinfo',str(b/(n.lower()+'.cmo'))],text=True)for n in desired}; imports={n:set(re.findall(r'^\s*[0-9a-f-]{32}\s+([A-Z][A-Za-z0-9_]+)$',x.split('Required globals:')[0],re.M))-{n}for n,x in infos.items()};affected={'Source_accepted_runtime_selection'}
while True:
 more={n for n in desired if imports[n]&affected};new=affected|more
 if new==affected:break
 affected=new
print('decoder extension',len(desired),'affected clean original-name rebuild',len(affected),sorted(affected)); print('draft imports',sorted(n for n in desired if 'Source_nested_prepared_decoder' in imports[n]))
Path('/tmp/hol-decoder-clean-plan.json').write_text(json.dumps({'desired':sorted(desired),'affected':sorted(affected),'imports':{n:sorted(x)for n,x in imports.items()},'common_frozen_sha256':hashlib.sha256(Path('/tmp/hol-resume-common-frozen.json').read_bytes()).hexdigest()},indent=2)+'\n')
