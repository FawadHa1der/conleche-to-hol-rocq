"""Finite source/pure review of selected-array and final logical-slot laws."""
from pathlib import Path
import ast
import builtins
import contextlib
import hashlib
import io
import json
import os
import re
import socket
import stat
import subprocess
import sys
from unittest.mock import patch

R = Path('/workspace/conleche-to-hol-rocq')
C = 'verification/cloud/'
D = C+'evidence/name-promotion-f9-scratch-reset-physical-slots-independent-v1/'
A = C+'evidence/name-promotion-f9-scratch-reset-physical-slots-source-v1/'
OLD = C+'evidence/name-promotion-f9-scratch-reset-physical-laws-independent-v1/'
PINS = {}

def read(path, expected=None, size=None):
    assert path.startswith(('rocq/',C)) and str(Path(path))==path and '..'not in Path(path).parts
    assert Path(path).name!='.env' and Path(path).suffix!='.env'
    p=R/path; assert p.resolve()==p
    ident=lambda s:(s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
    s=p.lstat(); assert stat.S_ISREG(s.st_mode)and s.st_nlink==1
    raw=p.read_bytes(); assert ident(p.lstat())==ident(s)
    row={'path':path,'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}
    if expected is not None:assert row['sha256']==expected,path
    if size is not None:assert len(raw)==size,path
    if path in PINS:assert PINS[path]==row
    PINS[path]=row
    return raw

def doc(path,expected=None):return json.loads(read(path,expected))

def write(name,value):
    with(R/(D+name)).open('x')as f:json.dump(value,f,sort_keys=True,indent=2);f.write('\n')

manifest=doc(A+'manifest.json','fe943d6f000eb0c51eab5f5a7b59ea488222cc190dacf29be86a37cf9244f7ff')
doc(A+'freeze.json','338e839f7b80b405a831b0c49345a4e9835c825c57aa7fd7f06fc40e0e590f6e')
assert len(manifest['files'])==15
for path,row in manifest['files'].items():read(path,row['sha256'],row['bytes'])
inputs=doc(A+'input-pins.json','ba17ea0ca3f7f3106c26f118a0968560ce7562bd206b2741314fc97d12591d45')
assert len(inputs['files'])==614
for path,row in inputs['files'].items():read(path,row['sha256'],row['bytes'])
helper=read(OLD+'review_source.py','38d968096c6f787bdf4dd73ca2d777f092e7e43689f32bc5a5431be3d4daef70')
tree=ast.parse(helper);nodes=[n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='mask'];assert len(nodes)==1
mask_ns={};exec(compile(ast.Module(body=nodes,type_ignores=[]),'reviewed pure comment mask','exec'),mask_ns);mask=mask_ns['mask']
closure=doc(A+'dependencies.json','888509c592253733ba54c917cd4367336d84fc7a0657f88f6ba349e777ab205b')
targets=['AguaLArenaScratchResetSelectedArray','AguaLArenaScratchResetLogicalSlots']
assert closure['targets']==targets and closure['module_count']==len(closure['modules'])==429
pattern=re.compile(r'\bFrom\s+(ConLeche|Stdlib|Coq)\s+Require\s+(?:Import|Export)\s+([\w.\s]+?)\.(?=\s|$)')
graph={}
for name,row in closure['modules'].items():
    assert row['path']=='rocq/'+name+'.v'
    text=mask(read(row['path'],row['sha256'],row['bytes']).decode());deps=[]
    for m in pattern.finditer(text):
        if m[1]=='ConLeche':deps+=m[2].split()
    assert not re.search(r'(?:^|\.(?=\s|$))\s*(?:From\s+\S+\s+)?(?:Require|Load)\s+',pattern.sub('',text))
    graph[name]=sorted(set(deps));assert graph[name]==row['imports']
assert sum(map(len,graph.values()))==closure['edge_count']==4139
visited,active=set(),set()
def visit(name):
    assert name not in active
    if name in visited:return
    active.add(name)
    for dep in graph[name]:visit(dep)
    active.remove(name);visited.add(name)
for name in targets:visit(name)
assert visited==set(graph)
seen=set()
for name in closure['order']:
    assert name not in seen and set(graph[name])<=seen;seen.add(name)
assert seen==visited
anchors=[];proofs=0
for module in targets:
    path='rocq/'+module+'.v';raw=read(path);text=mask(raw.decode());lines=raw.splitlines(keepends=True)
    assert not re.search(r'\b(?:Axiom|Axioms|Admitted|admit|Parameter|Parameters|Abort|Conjecture)\b',text)
    declarations=list(re.finditer(r'\b(?:Lemma|Theorem)\s+(\w+)',text))
    for i,m in enumerate(declarations):
        end=declarations[i+1].start()if i+1<len(declarations)else text.index('End '+module+'.')
        lo,hi=text[:m.start()].count('\n')+1,text[:end].count('\n')
        anchors.append({'path':path,'declaration':m[1],'first_line':lo,'last_line':hi,
                        'span_sha256':hashlib.sha256(b''.join(lines[lo-1:hi])).hexdigest()})
    n=len(re.findall(r'\bProof\.',text));assert n==len(re.findall(r'\bQed\.',text));proofs+=n
assert proofs==len(anchors)==19
selected=read('rocq/'+targets[0]+'.v').decode();logical=read('rocq/'+targets[1]+'.v').decode()
assert 'NoDup arrays -> In selected arrays ->'in selected
assert 'NameStores graph m -> ResetNameConstructor c ->'in logical
assert 'bound(W 62)(words m(tier0 1))=true ->'in logical
assert 'lookup p "scratch_reset"=Some exactScratchReset ->'in logical
assert 'invoke p(exec p fuel)"scratch_reset"[W 0]s=Ok(values,final)'in logical
assert 'destruct(scratch_reset_success p fuel s values final(W 0)Code Run)'in logical
for prior in ['name-promotion-f9-scratch-reset-execution-source-v1.json','name-promotion-f9-scratch-reset-physical-laws-source-v1.json']:
    for path,row in doc(C+prior)['source_files'].items():read(path,row['sha256'],row['bytes'])

model_raw=read(OLD+'test_pure_models.py','e7abe5cf57e12bf8158a598af1562ff5a4537037894aba0a5e7ed88e0cea4a2d')
model_tree=ast.parse(model_raw)
function_names={'deny','audit','pure','decode','load','put','clear','top_memory','top_checked','reset','live','pool_ok'}
functions=[n for n in model_tree.body if isinstance(n,ast.FunctionDef)and n.name in function_names]
assert len(functions)==len(function_names)
constants=[n for n in model_tree.body if isinstance(n,ast.Assign)and
           any(isinstance(t,ast.Name)and t.id in {'SLOTS','COUNTS','NAMES'}for t in n.targets)]
word_constants=[n for n in model_tree.body if isinstance(n,ast.Assign)and
                any(isinstance(t,ast.Tuple)and [v.id for v in t.elts if isinstance(v,ast.Name)]==['M','E','L','P']for t in n.targets)]
assert len(constants)==3 and len(word_constants)==1
ns={'contextlib':contextlib,'patch':patch,'builtins':builtins,'io':io,'os':os,'socket':socket,
    'subprocess':subprocess,'DENIED':[],'active':False}
exec(compile(ast.Module(body=constants+word_constants+functions,type_ignores=[]),'frozen independent finite model helpers','exec'),ns)
sys.addaudithook(ns['audit'])
M,E,L,P=[ns[x]for x in ['M','E','L','P']];SLOTS=ns['SLOTS'];NAMES=ns['NAMES']
load,clear,reset,decode=[ns[x]for x in ['load','clear','reset','decode']]
author_model_raw=read(C+'evidence/name-promotion-f9-scratch-reset-physical-laws-source-v1/pure_fixtures.py',
    '3834d35a31c6c52ce850c420523eda9473c9686252ee7192ca21e157a357e553')
author_new_raw=read(A+'pure_fixtures.py','efc9dbd8f5af2ed17366fa6d3fe9b8b1d62e3a2afb80696b457d30c8f59c533d')
expected=doc(A+'fixture-results.json')
cases=[]
def check(name,condition,probes=1,kind='positive'):
    assert condition,name
    cases.append({'case':name,'passed':True,'finite_probes':probes,'kind':kind})
def folded(order,memory):
    for array in order:memory=clear(memory,(array,True))
    return memory

with ns['pure']():
    am={'__name__':'retained_author_model'};af={}
    exec(compile(author_model_raw,'retained author model','exec'),am)
    exec(compile(author_new_raw,'retained author projection fixtures','exec'),af)
    replay=am['run_checks']();new_author=af['run_checks'](am)
    check('exact_author174_replay',replay['passed']==expected['replayed_prior_cases']==174,174)
    check('exact_author135_projection_fixtures',new_author==expected['new_transcription_checks']and new_author['passed']==135,135)
    for count in (0,1,4,6,8,12,31):
        for offset in (0,5,M-2,M-1,M-8):
            before={(1,False):(9,),(62,False):(7,),(77,True):(3,4)}
            for array in SLOTS:
                before[(array,True)]=((count-8)%M,offset)+tuple(100+array+i for i in range(48))
                before[(array,False)]=(array,)
            expected_projection={a:clear(before,(a,True))[(a,True)]for a in SLOTS}
            for label,order in [('forward',SLOTS),('reverse',tuple(reversed(SLOTS))),('rotated',SLOTS[7:]+SLOTS[:7])]:
                after=folded(order,before)
                check(f'all19_projection:{count}:{offset}:{label}',
                      all(after[(a,True)]==expected_projection[a]for a in SLOTS)and
                      all(after[a]==before[a]for a in before if a not in{(s,True)for s in SLOTS}),19)
    malformed={(34,True):(M-4,M-2)+(99,)*16}
    once=clear(malformed,(34,True))
    check('duplicate_selected_array_breaks_projection',folded((34,34),malformed)[(34,True)]!=once[(34,True)],kind='counterexample')
    check('missing_membership_breaks_projection',folded((),malformed)[(34,True)]!=once[(34,True)],kind='counterexample')
    check('generic_projection_does_not_preserve_malformed_headers',once[(34,True)][:2]!=malformed[(34,True)][:2],kind='counterexample')
    for selected_id in SLOTS:
        before={(selected_id,True):(0,3)+(73,)*24,(selected_id,False):(11,),(1,False):(1,2)}
        other={(selected_id,True):before[(selected_id,True)],(selected_id,False):(99,100),(62,False):(4,)}
        check(f'selected_local_congruence:{selected_id}',clear(before,(selected_id,True))[(selected_id,True)]==clear(other,(selected_id,True))[(selected_id,True)])
    for epoch in (0,1,L-1,L,L+E-1,M-1):
        for flag in (0,1,M-1):
            ctl=list(range(63));ctl[62]=epoch;ctl[0]=P+5
            before={(1,False):tuple(ctl),(62,False):(3,)}
            for a in SLOTS:
                n=8 if a in NAMES else(0,1,4,6,12)[a%5]
                off=3 if a in NAMES else(M-2 if a%2 else 0)
                xs=[(n-8)%M,off]+[31]*(off+2*n if a in NAMES else 32)
                if a in NAMES:
                    for j in range(n):xs[off+2+2*j]=epoch if j%2==0 else min(M-1,epoch+(1<<26))
                before[(a,True)]=tuple(xs)
            after=reset(before,flag)
            headers=all(after[(a,True)][:2]==before[(a,True)][:2]for a in NAMES)
            free=all(decode(load(after,(a,True),load(after,(a,True),1)+2+2*j),load(after,(1,False),62))==0for a in NAMES for j in range(8))
            geometry=all(len(after[(a,True)])==len(before[(a,True)])and
                         2+load(after,(a,True),1)+2*((load(after,(a,True),0)+8)%M)<=len(after[(a,True)])for a in NAMES)
            check(f'three_name_final_model_headers_layout_free:{epoch}:{flag}',headers and free and geometry,24)
    missing_ctl={(1,False):(0,)*42,(62,False):(0,)}
    for a in SLOTS:missing_ctl[(a,True)]=(0,0)+(1,)*16
    incomplete=reset(missing_ctl,0)
    check('CTL62_guard_cannot_be_dropped_from_pure_slot_model',
          len(missing_ctl[(1,False)])<=62 and load(incomplete,(1,False),62)==0 and
          decode(load(incomplete,(34,True),2),load(incomplete,(1,False),62))==1,kind='counterexample')
    check('successful_head_requires_initial_CTL62_read',not(62<len(missing_ctl[(1,False)])),kind='scope_check')
    check('no_prohibited_fixture_operation_attempts',ns['DENIED']==[])

for path,pin in list(PINS.items()):read(path,pin['sha256'],pin['bytes'])
write('source-check-results.json',{'schema':'f9_physical_slots_independent_source_checks_v1',
    'input_pins':614,'author_manifest_members':15,'modules':429,'edges':4139,
    'independently_reconstructed_provisional_closure':True,'new_uncompiled_scripts':19,
    'all_prior_seven_execution_and_three_local_law_sources_unchanged':True,
    'explicit_success_lookup_and_invoke_hypotheses_preserved':True,'CTL62_guard_derived_by_existing_success_theorem':True,
    'source_only':True,'compiler_kernel_or_original_access':False,'proof_acceptance':False,'full_port_complete':False})
write('source-anchors.json',{'schema':'f9_physical_slots_independent_source_anchors_v1','anchors':anchors,'source_only':True,'full_port_complete':False})
write('author-fixture-reproduction.json',{'prior':replay,'new':new_author,'source_only':True,'proof_acceptance':False,'full_port_complete':False})
write('independent-model-results.json',{'schema':'f9_physical_slots_independent_models_v1','groups':len(cases),'passed':len(cases),
    'counterexample_groups':sum(c['kind']=='counterexample'for c in cases),'cases':cases,
    'guarded_operation_attempts':ns['DENIED'],
    'scope':'Finite Python integer/list models; the name fixtures supply layout and decoded-capacity arithmetic, not a complete NameStores model or an actual successful Rocq invocation.',
    'source_only':True,'compiler_kernel_or_original_access':False,'proof_acceptance':False,'full_port_complete':False})
write('retained-input-pins.json',{'schema':'f9_physical_slots_independent_retained_pins_v1','files':[PINS[p]for p in sorted(PINS)],'all_rehashed_unchanged':True,'full_port_complete':False})
print(json.dumps({'source_modules':429,'source_edges':4139,'input_pins':614,'new_uncompiled_scripts':19,
    'pure_groups':len(cases),'counterexamples':sum(c['kind']=='counterexample'for c in cases),
    'author174_and135_exactly_reproduced':True,'source_only':True,'full_port_complete':False}))
