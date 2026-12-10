"""Additive source-only strict identity correction. V1 source remains immutable."""
import ast,difflib,hashlib,json
from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');E=C/'evidence'
OLD=E/'hol-remaining100-success-portable-source-v1';H=E/'hol-remaining100-success-portable-source-v2'
GUARD=E/'guard-hol-remaining100-completed-audit-v3.py'
def read(p,d):
 b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==d;return b
old=read(OLD/'worker.py','c786b950f953f375fbc31b45b5a8883b896b8abb25f97a77409b1ca430037528')
guard=read(GUARD,'78662532b88691c4624dbd4f79e421cf3078fb819d2d102100dd5e5a4738d902')
recipe=read(OLD/'make-recipe.py','8deaf8b66105783c1bccf23b43ceef26469c5801f79576a09c60bb56a763f573')
manifest=read(OLD/'manifest.json','bf798a68bf0d7e7564557316a528f96ed9305239615d7b38b4d6a5e6f11f9af1')
pins=json.loads(manifest)['checked_files']
for p,h in pins.items():read(Path(p),h)
oldtree=ast.parse(old);gtree=ast.parse(guard);names=['require','integer','leader','parse_fresh_proc_stat']
gdefs={n.name:n for n in gtree.body if isinstance(n,ast.FunctionDef)}
source=old.decode().replace("HERE=E/'hol-remaining100-success-portable-source-v1'","HERE=E/'hol-remaining100-success-portable-source-v2'")
new_function='''def validate_control_identity(identity,pid,parent=None):
    need(type(identity)is dict and set(identity)=={'pid','ppid','pgrp','session','start_ticks','state','raw_stat'},'closed control identity')
    positive(pid)
    for key in ('pid','ppid','pgrp','session','start_ticks'):positive(identity[key])
    raw=identity['raw_stat'];need(type(raw)is str and '\\x00'not in raw,'complete raw control stat')
    parsed=parse_fresh_proc_stat(str(pid),raw)
    fields=(raw[:-1] if raw.endswith('\\n') else raw).rpartition(') ')[2].split(' ')
    need(len(fields)==50,'exact Linux stat field count')
    parsed.update(ppid=int(fields[1]),session=int(fields[3]))
    need(same(identity,parsed) and (parent is None or identity['ppid']==positive(parent)),'exact primitive/raw control aliases and parent')
    return identity
'''
begin=source.index("        identity=outcome[key];positive(identity['pid'])")
end=source.index("    leader=receipt['leader'];",begin)
source=source[:begin]+"        validate_control_identity(outcome[key],pid,parent)\n"+source[end:]
begin=source.index("    leader=receipt['leader'];")
end=source.index('\ndef recombine(',begin)
source=source[:begin]+"    receipt_leader=leader(receipt['leader'])\n    need(receipt_leader['ppid']==runner,'receipt parent is recorded runner')\n\n"+source[end:]
at=source.index('def validate_terminal(')
source=source[:at]+'\n\n'.join(ast.unparse(gdefs[n]) for n in names)+'\n\n'+new_function+'\n'+source[at:]
compile(source,str(H/'worker.py'),'exec',dont_inherit=True,optimize=0)
with (H/'worker.py').open('x') as f:f.write(source)
worker_sha=hashlib.sha256(source.encode()).hexdigest()
newrecipe=recipe.decode().replace("HERE=E/'hol-remaining100-success-portable-source-v1'","HERE=E/'hol-remaining100-success-portable-source-v2'")
newrecipe=newrecipe.replace("WORKER_SHA='c786b950f953f375fbc31b45b5a8883b896b8abb25f97a77409b1ca430037528'","WORKER_SHA="+repr(worker_sha))
assert "c786b950f953f375fbc31b45b5a8883b896b8abb25f97a77409b1ca430037528" not in newrecipe
compile(newrecipe,str(H/'make-recipe.py'),'exec',dont_inherit=True,optimize=0)
with (H/'make-recipe.py').open('x') as f:f.write(newrecipe)
for n in ('exact-source-dispatch-guard.py.txt','root-bindings-template.json'):
 with (H/n).open('xb') as f:f.write((OLD/n).read_bytes())
for name,before,after in [('worker',old.decode(),source),('recipe',recipe.decode(),newrecipe)]:
 with (H/(name+'-delta.diff')).open('x') as f:f.writelines(difflib.unified_diff(before.splitlines(True),after.splitlines(True),fromfile=str(OLD/(name+'.py')),tofile=str(H/(name+'.py'))))
newtree=ast.parse(source);defs=lambda t:{n.name:n for n in t.body if isinstance(n,ast.FunctionDef)}
olddefs=defs(oldtree);newdefs=defs(newtree)
unchanged=[]
for n,node in olddefs.items():
 if n!='validate_terminal':assert ast.dump(node,include_attributes=False)==ast.dump(newdefs[n],include_attributes=False);unchanged.append(n)
for n in names:assert ast.dump(newdefs[n],include_attributes=False)==ast.dump(gdefs[n],include_attributes=False)
test=(OLD/'test-pure.py').read_text().replace('/hol-remaining100-success-portable-source-v1\'','/hol-remaining100-success-portable-source-v2\'').replace("H/'pure-results.json'","H/'inherited-pure-results.json'")
with (H/'test-inherited-pure.py').open('x') as f:f.write(test)
dep=json.loads((OLD/'source-dependencies.json').read_bytes())
dep['source_only_dependencies'].update({str(OLD/'worker.py'):hashlib.sha256(old).hexdigest(),str(OLD/'make-recipe.py'):hashlib.sha256(recipe).hexdigest(),str(GUARD):hashlib.sha256(guard).hexdigest(),str(OLD/'manifest.json'):hashlib.sha256(manifest).hexdigest()})
dep['unchanged_v1_worker_functions']=unchanged;dep['exact_guard_function_copies']=names
with (H/'source-dependencies.json').open('x') as f:json.dump(dep,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'worker_sha256':worker_sha,'recipe_builder_sha256':hashlib.sha256(newrecipe.encode()).hexdigest(),'unchanged_v1_functions':len(unchanged),'guard_copies':names,'operational_calls':False},sort_keys=True))
