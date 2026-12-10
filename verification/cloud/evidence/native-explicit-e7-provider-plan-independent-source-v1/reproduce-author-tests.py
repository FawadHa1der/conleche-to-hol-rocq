"""Rerun exact author fixtures with only result destinations redirected; no providers."""
from pathlib import Path
import ast,builtins,collections,contextlib,copy,hashlib,io,json,os,re,socket,stat,subprocess,sys
from unittest.mock import patch
ROOT=Path('/workspace/conleche-to-hol-rocq');C=ROOT/'verification/cloud';E=C/'evidence'
AUTHOR=E/'native-explicit-e7-provider-plan-source-v1';HERE=E/'native-explicit-e7-provider-plan-independent-source-v1'
INDEX=E/'native-explicit-e7-provider-plan-portable-v1/files.json'
index_raw=INDEX.read_bytes();assert hashlib.sha256(index_raw).hexdigest()=='f6454f31811f8fa5068aadf320001f8c4c6a1389c5da15a0f86a33e99a8a2f74'
rows=json.loads(index_raw)['files'];assert len(rows)==64
pins={}
for row in rows:
 p=ROOT/row['path'];raw=p.read_bytes();assert len(raw)==row['bytes']and hashlib.sha256(raw).hexdigest()==row['sha256'];pins[str(p)]=row
allowed=set(pins)|{str(INDEX),str(Path(__file__))}
outputs={str(HERE/n)for n in('author-pure-results-v1.json','author-supplement-results-v1.json','author-output-transform.json','retained-input-pins.json')}
def audit(event,args):
 if event=='open':
  raw=args[0]
  if not isinstance(raw,int):assert type(raw)is str and raw in allowed|outputs,('finite source-only open',raw)
 if event.startswith(('subprocess.','socket.'))or event in('os.system','os.fork','os.posix_spawn','os.exec'):raise RuntimeError('source-only process/network refused')
sys.addaudithook(audit)
transforms=[]
for original,expected,result in(
 ('test_provider_plan.py','ca51d5e551eef6b4788a639a59122896f3c94ae8b1a445bfe2a2b686b8183a50','author-pure-results-v1.json'),
 ('test_provider_plan_supplement_v1.py','eca61a1e8d799260ae10c7e3e0ddd12618848276530a36326196c38759443e08','author-supplement-results-v1.json')):
 path=AUTHOR/original;raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==expected
 tree=ast.parse(raw);before=ast.dump(tree,include_attributes=False);changes=[]
 if original=='test_provider_plan.py':
  node=next(n for n in tree.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='RESULT')
  changes.append({'old':ast.unparse(node.value),'new':str(HERE/result)})
  node.value=ast.Call(func=ast.Name(id='Path',ctx=ast.Load()),args=[ast.Constant(str(HERE/result))],keywords=[])
 else:
  nodes=[n for n in ast.walk(tree)if isinstance(n,ast.Constant)and n.value=='supplement-results-v1.json'];assert len(nodes)==1
  changes.append({'old':nodes[0].value,'new':str(HERE/result)});nodes[0].value=str(HERE/result)
 ast.fix_missing_locations(tree)
 namespace={'__name__':'__main__','__file__':str(path)}
 exec(compile(tree,str(path),'exec',dont_inherit=True,optimize=0),namespace)
 transformed=ast.dump(tree,include_attributes=False)
 transforms.append({'original_path':str(path.relative_to(ROOT)),'original_sha256':expected,
                    'only_changes':changes,'original_ast_sha256':hashlib.sha256(before.encode()).hexdigest(),
                    'adapted_ast_sha256':hashlib.sha256(transformed.encode()).hexdigest()})
for p,row in pins.items():
 raw=Path(p).read_bytes();assert len(raw)==row['bytes']and hashlib.sha256(raw).hexdigest()==row['sha256']
for name,value in(
 ('author-output-transform.json',{'schema':'e7_independent_author_output_redirection_v1','transforms':transforms,'author_bytes_modified':False}),
 ('retained-input-pins.json',{'schema':'e7_independent_retained_input_pins_v1','files':rows,'count':64,'actual_provider_paths_followed':False})):
 with(HERE/name).open('x')as f:json.dump(value,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'author_cases_reproduced':192,'retained_files_rehashed':64,'actual_provider_access':False,'full_port_complete':False}))
