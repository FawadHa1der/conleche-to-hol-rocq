"""Source assembly only. No archive or original inventory descriptor is opened."""
from pathlib import Path
import ast,hashlib,json
ROOT=Path('/workspace/conleche-to-hol-rocq');E=ROOT/'verification/cloud/evidence'
HERE=E/'hol-completed-audit-portable-source-v1'
BASE=E/'preserve-hol-completed-audit-failure-v1.py'
raw=BASE.read_bytes();assert hashlib.sha256(raw).hexdigest()=='d5805c077661073e08779e726f5afc00bff6d9a0c89aecf660be81278397096f'
tree=ast.parse(raw);text=raw.decode();lines=text.splitlines(keepends=True)
names=('need','same','strict_json','lexical','ancestors','stat_identity','opened','row','file_bytes','check_member','complete_gzip','check_padding')
pieces=[];rows=[]
for name in names:
 node=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name==name)
 start=min([node.lineno,*[d.lineno for d in node.decorator_list]])
 pieces.append(''.join(lines[start-1:node.end_lineno]))
 rows.append({'name':name,'ast_sha256':hashlib.sha256(ast.dump(node,include_attributes=False).encode()).hexdigest()})
header='"""Independent full archive validation and exact portable split; future root serial job only."""\nimport contextlib,datetime,decimal,hashlib,json,math,os,re,stat,sys,tarfile,zlib\nfrom pathlib import Path,PurePosixPath\nSTAT_KEYS=("mode","uid","gid","dev","ino","nlink","size","mtime_ns","ctime_ns")\n\n'
body=(HERE/'worker-body.py.txt').read_text()
content=header+'\n\n'.join(pieces)+'\n\n'+body
with (HERE/'worker.py').open('x')as f:f.write(content)
with (HERE/'inherited-helper-asts.json').open('x')as f:json.dump({'baseline':str(BASE),'baseline_sha256':hashlib.sha256(raw).hexdigest(),'helpers':rows},f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'worker_sha256':hashlib.sha256(content.encode()).hexdigest(),'inherited_helpers':len(rows),'actual_archive_read':False}))
