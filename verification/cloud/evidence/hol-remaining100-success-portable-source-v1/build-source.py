"""Build additive source from finite pinned source buffers; no operational helper calls."""
import ast,difflib,hashlib,json
from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');E=C/'evidence';H=E/'hol-remaining100-success-portable-source-v1'
OLD=E/'hol-completed-audit-portable-source-v1/worker.py'
PRODUCER=E/'hol-remaining100-success-preservation-source-v1/worker.py'
old=OLD.read_bytes();assert hashlib.sha256(old).hexdigest()=='a48ae1efc6c9c02fe1b018c3b6be504fe341232b3b53fabade418aa40ae09385'
producer=PRODUCER.read_bytes();assert hashlib.sha256(producer).hexdigest()=='6af183d052e5f2f3b8261652e70835b51eaa22b6b7c548a437885e7bfa7dd6a3'
source_paths={
 E/'hol-remaining100-success-preservation-inventory-v1/inventory.json':'4aaa65b909b1723c5da3e7616a23df1847385a023f7f2c0131b3d87f714f38b9',
 E/'hol-remaining100-success-preservation-source-v1/extra-controls.json':'3652b34f27a88eac0392390774d20f151c1dc2178845bbdfd7315757a410f8fa',
 E/'hol-remaining100-success-preservation-source-v1/launch-recipe.json':'4f54118ba48fe0bc6d0b4a87a45b2472a4890736b498babc7087bc1e99b0d1dc',
 E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py':'35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3',
 E/'hol-remaining100-success-preservation-outer-source-v2/outer-command-template.json':None}
# Last source pin is fixed by the already independently reviewed combined source manifest.
author_manifest=E/'hol-remaining100-success-preservation-outer-source-v2/manifest.json'
raw=author_manifest.read_bytes();assert hashlib.sha256(raw).hexdigest()=='f247f52f3fc24750513df9c81ee4efadb041a0e549b0f3fa9effaee3062716f6'
source_paths[next(p for p,h in source_paths.items() if h is None)]=json.loads(raw)['checked_files'][str(E/'hol-remaining100-success-preservation-outer-source-v2/outer-command-template.json')]
for p,h in source_paths.items():assert hashlib.sha256(p.read_bytes()).hexdigest()==h
tree=ast.parse(old);ptree=ast.parse(producer);defs={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
names=['need','same','strict_json','lexical','ancestors','stat_identity','opened','row','file_bytes',
       'check_member','complete_gzip','check_padding','verify_tar','copy_exact','save']
pieces=['"""SOURCE ONLY: independent finite archive decoder and dynamic portable split."""',
 'import ast,base64,contextlib,datetime,decimal,hashlib,json,math,os,re,shlex,stat,sys,tarfile,zlib',
 'from pathlib import Path,PurePosixPath',
 'STAT_KEYS=("mode","uid","gid","dev","ino","nlink","size","mtime_ns","ctime_ns")']
for name in names:pieces.append(ast.unparse(defs[name]))
assigns={n.targets[0].id:n.value for n in ptree.body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name)}
pmain=next(n for n in ptree.body if isinstance(n,ast.FunctionDef) and n.name=='main')
report=next(n.value for n in pmain.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='report' for t in n.targets))
keys=[ast.literal_eval(k) for k in report.keys]
scope=ast.literal_eval(report.values[keys.index('scope')])
pieces+=['SOURCE_PINS='+repr({str(p):h for p,h in source_paths.items()}),
 'EXTERNAL='+repr(ast.literal_eval(assigns['EXTERNAL'])), 'MANIFEST_KEYS='+repr(set(keys)), 'MANIFEST_SCOPE='+repr(scope),
 (H/'worker-body.py.txt').read_text()]
new='\n\n'.join(pieces)+'\n';compile(new,str(H/'worker.py'),'exec',dont_inherit=True,optimize=0)
with (H/'worker.py').open('x') as f:f.write(new)
for name in names:
 newdef=next(n for n in ast.parse(new).body if isinstance(n,ast.FunctionDef) and n.name==name)
 assert ast.dump(newdef,include_attributes=False)==ast.dump(defs[name],include_attributes=False)
with (H/'worker-delta.diff').open('x') as f:f.writelines(difflib.unified_diff(old.decode().splitlines(True),new.splitlines(True),fromfile=str(OLD),tofile=str(H/'worker.py')))
with (H/'source-dependencies.json').open('x') as f:
 json.dump({'source_only_dependencies':{str(OLD):hashlib.sha256(old).hexdigest(),str(PRODUCER):hashlib.sha256(producer).hexdigest(),
 str(author_manifest):hashlib.sha256(raw).hexdigest(),**{str(p):h for p,h in source_paths.items()}},
 'unchanged_helper_functions':names,'actual_runtime_inputs_read':False,'proof_acceptance':False,'full_port_complete':False},f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'worker_sha256':hashlib.sha256(new.encode()).hexdigest(),'unchanged_helper_count':len(names),'operational_calls':False},sort_keys=True))
