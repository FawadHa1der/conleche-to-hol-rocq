"""Independent retained-source review of pool composition; no actual artifacts."""
from pathlib import Path
import ast
import hashlib
import json
import re
import stat

R=Path('/workspace/conleche-to-hol-rocq');C='verification/cloud/'
A=C+'evidence/name-promotion-f9-scratch-reset-pool-composition-source-v1/'
D=C+'evidence/name-promotion-f9-scratch-reset-pool-composition-independent-v1/'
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

manifest=doc(A+'manifest.json','a55330153ab3b323a6bdf5550a88b5fb563973f7d4eb503293a104724ec5d5e1')
doc(A+'freeze.json','e13e8021b5b4d4bf621c6f79925904c6ef8c2e85e9255a6aff6ec68d70ea0307')
terminal=doc(C+'evidence/name-promotion-f9-scratch-reset-pool-composition-source-terminal-v1.json',
    '093c7e38714b530b7149cb0d5fb3cbe532f9af8b1d8a20c7eff974bd5aa5e3a0')
assert terminal['tool_result']['exit_code']==0 and len(manifest['files'])==15
for path,row in manifest['files'].items():read(path,row['sha256'],row['bytes'])
inputs=doc(A+'input-pins.json','d47d031975002f497276573faa8de47a8f139dc4c77604e070f54d93ce7d52a7')
assert len(inputs['files'])==632
for path,row in inputs['files'].items():read(path,row['sha256'],row['bytes'])
helper=read(C+'evidence/name-promotion-f9-scratch-reset-physical-laws-independent-v1/review_source.py',
    '38d968096c6f787bdf4dd73ca2d777f092e7e43689f32bc5a5431be3d4daef70')
defs=[n for n in ast.parse(helper).body if isinstance(n,ast.FunctionDef)and n.name=='mask'];assert len(defs)==1
ns={};exec(compile(ast.Module(body=defs,type_ignores=[]),'retained pure source mask','exec'),ns);mask=ns['mask']
closure=doc(A+'dependencies.json','6d60c20e0395ed6d87e21247bda94411aceadaaa9498c801b08800989d160e76')
targets=['AguaLArenaScratchReset'+s for s in ['PoolAccess','PoolResult','Slices']]
assert closure['targets']==targets and closure['module_count']==len(closure['modules'])==590
pattern=re.compile(r'\bFrom\s+(ConLeche|Stdlib|Coq)\s+Require\s+(?:Import|Export)\s+([\w.\s]+?)\.(?=\s|$)')
graph={}
for module,row in closure['modules'].items():
    assert row['path']=='rocq/'+module+'.v'
    text=mask(read(row['path'],row['sha256'],row['bytes']).decode());deps=[]
    for match in pattern.finditer(text):
        if match[1]=='ConLeche':deps.extend(match[2].split())
    assert not re.search(r'(?:^|\.(?=\s|$))\s*(?:From\s+\S+\s+)?(?:Require|Load)\s+',pattern.sub('',text))
    graph[module]=sorted(set(deps));assert graph[module]==row['imports']
assert sum(map(len,graph.values()))==closure['edge_count']==5411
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
assert proofs==24 and len(anchors)==25
prior_count=0
for name in ['execution','physical-laws','physical-slots']:
    old=doc(C+'name-promotion-f9-scratch-reset-'+name+'-source-v1.json')
    for path,row in old['source_files'].items():read(path,row['sha256'],row['bytes']);prior_count+=1
assert prior_count==12
drafts=doc(A+'initial-drafts/manifest.json');assert len(drafts['files'])==3
for name,row in drafts['files'].items():read(A+'initial-drafts/'+name,row['sha256'],row['bytes'])
for path,row in list(PINS.items()):read(path,row['sha256'],row['bytes'])
write('source-check-results-v1.json',{'schema':'f9_pool_composition_independent_source_checks_v1',
    'input_pins':632,'author_manifest_members':15,'provisional_modules':590,'provisional_edges':5411,
    'independent_lexical_dependency_census_complete':True,'new_uncompiled_proof_scripts':24,
    'new_declaration_anchors':25,'all_twelve_prior_modules_unchanged':True,'initial_drafts_preserved':3,
    'statement_level_source_blocker_identified':False,'V1_checked_fixture_defect_is_separate':True,
    'source_only':True,'compiler_kernel_or_original_access':False,'proof_acceptance':False,'full_port_complete':False})
write('source-anchors-v1.json',{'schema':'f9_pool_composition_independent_source_anchors_v1','anchors':anchors,'source_only':True,'full_port_complete':False})
write('retained-input-pins-v1.json',{'schema':'f9_pool_composition_independent_retained_pins_v1','files':[PINS[p]for p in sorted(PINS)],'all_rehashed_unchanged':True,'full_port_complete':False})
print(json.dumps({'modules':590,'edges':5411,'input_pins':632,'uncompiled_scripts':24,
    'all_twelve_prior_modules_unchanged':True,'V1_fixture_defect_remains_open':True,'source_only':True,'full_port_complete':False}))
