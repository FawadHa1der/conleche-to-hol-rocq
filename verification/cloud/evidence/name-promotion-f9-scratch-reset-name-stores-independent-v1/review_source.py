"""Independent retained-source review of full physical NameStores; no actual artifacts."""
from pathlib import Path
import ast
import hashlib
import json
import re
import stat

R=Path('/workspace/conleche-to-hol-rocq');C='verification/cloud/'
A=C+'evidence/name-promotion-f9-scratch-reset-name-stores-source-v1/'
D=C+'evidence/name-promotion-f9-scratch-reset-name-stores-independent-v1/'
PINS={}
def read(path,sha=None,size=None):
    assert path.startswith(('rocq/',C))and str(Path(path))==path and '..'not in Path(path).parts
    assert Path(path).name!='.env'and Path(path).suffix!='.env'
    p=R/path;assert p.resolve()==p
    identity=lambda s:(s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
    s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1
    b=p.read_bytes();assert identity(p.lstat())==identity(s)
    row={'path':path,'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
    if sha is not None:assert row['sha256']==sha,path
    if size is not None:assert len(b)==size,path
    if path in PINS:assert PINS[path]==row
    PINS[path]=row;return b
def doc(path,sha=None):return json.loads(read(path,sha))
def write(name,value):
    with(R/(D+name)).open('x')as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')

manifest=doc(A+'manifest.json','9251e130388519f5bd46ab864e2f7e57fd6a879f4524e31b465fc941872cdca2')
doc(A+'freeze.json','136117dd99d4187595c569ff78f1a2508fb15c80dde636425d42b6a2d48bfa19')
terminal=doc(C+'evidence/name-promotion-f9-scratch-reset-name-stores-source-terminal-v1.json',
    '9e67a2fce38330a9dcd9b1814e2f2eaa1e77bb4e30b98e26fd642b016706a09d')
assert terminal['tool_result']['exit_code']==0 and len(manifest['files'])==16
for path,row in manifest['files'].items():read(path,row['sha256'],row['bytes'])
inputs=doc(A+'input-pins.json','3c79bd1d6ab11313a62ab302f4edfb0ed00f8f6f8f835a086af6b8f3e035c3b5')
assert len(inputs['files'])==687
for path,row in inputs['files'].items():read(path,row['sha256'],row['bytes'])
helper=read(C+'evidence/name-promotion-f9-scratch-reset-physical-laws-independent-v1/review_source.py',
    '38d968096c6f787bdf4dd73ca2d777f092e7e43689f32bc5a5431be3d4daef70')
defs=[n for n in ast.parse(helper).body if isinstance(n,ast.FunctionDef)and n.name=='mask'];assert len(defs)==1
ns={};exec(compile(ast.Module(body=defs,type_ignores=[]),'retained pure source mask','exec'),ns);mask=ns['mask']
closure=doc(A+'dependencies.json','4266929bcc9f5d77813269c2a7b2c1e137a52abd491e4f26b3904bf3a9af2b6a')
targets=['AguaLArenaScratchReset'+s for s in ['NameControl','PersistentTables','NameStores']]
assert closure['targets']==targets and closure['module_count']==len(closure['modules'])==616
pattern=re.compile(r'\bFrom\s+(ConLeche|Stdlib|Coq)\s+Require\s+(?:Import|Export)\s+([\w.\s]+?)\.(?=\s|$)')
graph={}
for module,row in closure['modules'].items():
    assert row['path']=='rocq/'+module+'.v'
    text=mask(read(row['path'],row['sha256'],row['bytes']).decode());deps=[]
    for match in pattern.finditer(text):
        if match[1]=='ConLeche':deps.extend(match[2].split())
    assert not re.search(r'(?:^|\.(?=\s|$))\s*(?:From\s+\S+\s+)?(?:Require|Load)\s+',pattern.sub('',text))
    graph[module]=sorted(set(deps));assert graph[module]==row['imports']
assert sum(map(len,graph.values()))==closure['edge_count']==5654
visited,active=set(),set()
def visit(module):
    assert module not in active
    if module in visited:return
    active.add(module)
    for dep in graph[module]:visit(dep)
    active.remove(module);visited.add(module)
for target in targets:visit(target)
assert visited==set(graph)
seen=set()
for module in closure['order']:
    assert module not in seen and set(graph[module])<=seen;seen.add(module)
assert seen==visited
proofs=0;anchors=[]
for target in targets:
    path='rocq/'+target+'.v';raw=read(path);text=mask(raw.decode());lines=raw.splitlines(keepends=True)
    assert not re.search(r'\b(?:Axiom|Axioms|Admitted|admit|Parameter|Parameters|Abort|Conjecture)\b',text)
    declarations=list(re.finditer(r'\b(?:Definition|Lemma|Theorem)\s+(\w+)',text))
    for i,m in enumerate(declarations):
        ending=declarations[i+1].start()if i+1<len(declarations)else text.index('End '+target+'.')
        lo,hi=text[:m.start()].count('\n')+1,text[:ending].count('\n')
        anchors.append({'path':path,'declaration':m[1],'first_line':lo,'last_line':hi,
            'span_sha256':hashlib.sha256(b''.join(lines[lo-1:hi])).hexdigest()})
    count=len(re.findall(r'\bProof\.',text));assert count==len(re.findall(r'\bQed\.',text));proofs+=count
assert proofs==23 and len(anchors)==24
prior_count=0
for name in ['execution','physical-laws','physical-slots','pool-composition']:
    old=doc(C+'name-promotion-f9-scratch-reset-'+name+'-source-v1.json')
    for path,row in old['source_files'].items():read(path,row['sha256'],row['bytes']);prior_count+=1
assert prior_count==15
drafts=doc(A+'initial-drafts/manifest.json');assert len(drafts['files'])==2
for name,row in drafts['files'].items():read(A+'initial-drafts/'+name,row['sha256'],row['bytes'])
composition=doc(A+'initial-drafts/composition-manifest.json')['file']
read(composition['path'],composition['sha256'],composition['bytes'])
for path,row in list(PINS.items()):read(path,row['sha256'],row['bytes'])
write('source-check-results-v1.json',{'schema':'f9_name_stores_independent_source_checks_v1',
    'input_pins':687,'author_manifest_members':16,'provisional_modules':616,'provisional_edges':5654,
    'independent_lexical_dependency_census_complete':True,'new_uncompiled_proof_scripts':23,
    'new_declaration_anchors':24,'all_fifteen_prior_modules_unchanged':True,'initial_drafts_preserved':3,
    'statement_level_source_blocker_identified':False,'only_corrected_prior_pool_fixture_is_reproduced':True,
    'source_only':True,'compiler_kernel_or_original_access':False,'proof_acceptance':False,'full_port_complete':False})
write('source-anchors-v1.json',{'schema':'f9_name_stores_independent_source_anchors_v1','anchors':anchors,'source_only':True,'full_port_complete':False})
write('retained-input-pins-v1.json',{'schema':'f9_name_stores_independent_retained_pins_v1','files':[PINS[p]for p in sorted(PINS)],'all_rehashed_unchanged':True,'full_port_complete':False})
print(json.dumps({'modules':616,'edges':5654,'input_pins':687,'uncompiled_scripts':23,
    'all_fifteen_prior_modules_unchanged':True,'uncompiled_tactic_status_remains_open':True,'source_only':True,'full_port_complete':False}))
