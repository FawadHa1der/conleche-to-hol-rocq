"""Independent event-stream and finite predicate checks of additive V2."""
from pathlib import Path
import ast
import builtins
import contextlib
import copy
import hashlib
import io
import json
import os
import socket
import subprocess
import sys
from unittest.mock import patch

R=Path('/workspace/conleche-to-hol-rocq');C='verification/cloud/'
A=C+'evidence/name-promotion-f9-scratch-reset-pool-composition-fixture-correction-v2/'
V1=C+'evidence/name-promotion-f9-scratch-reset-pool-composition-source-v1/'
D=C+'evidence/name-promotion-f9-scratch-reset-pool-composition-independent-v1/'
PINS={}
def read(path,sha=None,size=None):
    assert path.startswith(('rocq/',C))and str(Path(path))==path and '..'not in Path(path).parts
    p=R/path;assert p.resolve()==p and p.is_file()
    b=p.read_bytes();digest=hashlib.sha256(b).hexdigest()
    if sha is not None:assert digest==sha,path
    if size is not None:assert len(b)==size,path
    row={'path':path,'bytes':len(b),'sha256':digest}
    if path in PINS:assert PINS[path]==row
    PINS[path]=row;return b
def doc(path,sha=None):return json.loads(read(path,sha))
def write(name,value):
    with(R/(D+name)).open('x')as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')

manifest=doc(A+'manifest.json','02c303323ff123774703a1ec1254c9e22ed7f91a6299ac637094120acc8d43c8')
doc(A+'freeze.json','b9e6badd9f1fb946ad13e35ef2c35d7ca6a2c958e408f44c8405e75becc721d3')
for path,row in manifest['files'].items():read(path,row['sha256'],row['bytes'])
inputs=doc(A+'input-pins.json','6180c09edde9c10993f0daef5fee6fbe49405c34a408453f6062a6c2f9f4379a')
assert len(inputs['files'])==647
for path,row in inputs['files'].items():read(path,row['sha256'],row['bytes'])
terminal=doc(C+'evidence/name-promotion-f9-scratch-reset-pool-composition-fixture-correction-terminal-v2.json',
    'f9c9146ba84ce2f52d48a3d8e14741ee5e10e66b057e8e3959b0158d0ba7ff8e')
assert terminal['tool_result']['exit_code']==0
old=read(V1+'pure_fixtures.py','81be4877b570ec9bc3e6ce3ff69e11f3ce6814b3ca6ff9e498bd83d5e30f5b89')
new=read(A+'pure_fixtures.py','40c210cc5b780a36895efcd95900f8e8d664d2a79968ac774ace5fb0f07f0ee8')
def entry(raw):return next(n for n in ast.parse(raw).body if isinstance(n,ast.FunctionDef)and n.name=='run_checks')
def checked(raw):return next(n for n in entry(raw).body if isinstance(n,ast.FunctionDef)and n.name=='checked_reset')
old_checked=copy.deepcopy(checked(old));new_checked=checked(new)
loop=next(n for n in ast.walk(old_checked)if isinstance(n,ast.For)and isinstance(n.target,ast.Name)and n.target.id=='sa')
assert [n.targets[0].id for n in loop.body[:2]]==['count','cursor']
loop.body[:2]=reversed(loop.body[:2])
assert ast.dump(old_checked,include_attributes=False)==ast.dump(new_checked,include_attributes=False)
for name in ['check','pool_ok','slices_ok','make']:
    od=next(n for n in entry(old).body if isinstance(n,ast.FunctionDef)and n.name==name)
    nd=next(n for n in entry(new).body if isinstance(n,ast.FunctionDef)and n.name==name)
    assert ast.dump(od,include_attributes=False)==ast.dump(nd,include_attributes=False)
for anchor in doc(A+'source-order-anchors.json')['anchors']:
    raw=read(anchor['path'],anchor['file_sha256'])
    span=b''.join(raw.splitlines(keepends=True)[anchor['first_line']-1:anchor['last_line']])
    assert hashlib.sha256(span).hexdigest()==anchor['span_sha256']

helper=read(C+'evidence/name-promotion-f9-scratch-reset-physical-laws-independent-v1/test_pure_models.py',
    'e7abe5cf57e12bf8158a598af1562ff5a4537037894aba0a5e7ed88e0cea4a2d')
tree=ast.parse(helper)
names={'deny','audit','pure','load','put','clear','top_memory','reset','live','pool_ok'}
defs=[n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name in names];assert len(defs)==len(names)
M,E,L,P=1<<64,1<<32,1<<62,1<<40
SLOTS=(3,5,7,9,11,13,15,17,19,21,23,26,28,30,32,34,36,38,40)
COUNTS=(3,5,7,9,11,13,15,17,19,21,23,27,29,31,33,35,37,39,41)
ns={'contextlib':contextlib,'patch':patch,'builtins':builtins,'io':io,'os':os,'socket':socket,
    'subprocess':subprocess,'DENIED':[],'active':False,'M':M,'E':E,'L':L,'P':P,'SLOTS':SLOTS,'COUNTS':COUNTS}
exec(compile(ast.Module(body=defs,type_ignores=[]),'frozen pure independent helper definitions','exec'),ns)
sys.addaudithook(ns['audit'])
law_raw=read(C+'evidence/name-promotion-f9-scratch-reset-physical-laws-source-v1/pure_fixtures.py',
    '3834d35a31c6c52ce850c420523eda9473c9686252ee7192ca21e157a357e553')
slot_raw=read(C+'evidence/name-promotion-f9-scratch-reset-physical-slots-source-v1/pure_fixtures.py',
    'efc9dbd8f5af2ed17366fa6d3fe9b8b1d62e3a2afb80696b457d30c8f59c533d')
expected=doc(A+'fixture-results.json')['corrected_fixture']
selected=[n for n in entry(new).body if isinstance(n,(ast.ClassDef,ast.FunctionDef))and n.name in {'BoundsFailure','checked_reset'}]
assert len(selected)==2
checked_ns={'MOD':M,'LIMIT':L,'EPOCH':E,'POOL':P,'SLOTS':SLOTS,'COUNTS':COUNTS}
exec(compile(ast.Module(body=selected,type_ignores=[]),'selected corrected checked model','exec'),checked_ns)

class Bounds(Exception):pass
def reference(before):
    """Own literal checked memory-operation transcription, including event order."""
    mem={a:list(xs)for a,xs in before.items()};events=[]
    def op(kind,array,index,value=0):
        index%=M;events.append((kind,array,index))
        xs=mem.get(array,[])
        if not index<len(xs):raise Bounds(events[-1])
        if kind=='read':return xs[index]
        xs[index]=value%M
    try:
        if op('read',(1,False),62)>=L:
            for sa in SLOTS:
                cursor=(op('read',(sa,True),1)+2)%M
                count=(op('read',(sa,True),0)+8)%M
                assert count//4<=8,'finite fixture bound only'
                for block in range(count//4):
                    for off in range(8):op('write',(sa,True),cursor+8*block+off,0)
            op('write',(1,False),62,0)
        base=op('read',(1,False),62)
        op('write',(1,False),62,base+E)
        op('write',(1,False),1,0)
        for index in COUNTS:op('write',(1,False),index,0)
        top=op('read',(1,False),0)
        if top<P:op('write',(62,False),0,top)
        restored=op('read',(62,False),0)
        op('write',(1,False),0,restored)
        return {a:tuple(xs)for a,xs in mem.items()},events,None
    except Bounds as exc:return None,events,exc.args[0]

def make(epoch,top,saved,low=16,high=16):
    ctl=[0]*63;ctl[0],ctl[1],ctl[36],ctl[37],ctl[62]=top,1,2,2,epoch
    q=top if top<P else saved
    scratch_offset=P if top>=P else 0
    scratch_length=min(1,top-P)if top>=P else min(1,top)
    mem={(1,False):tuple(ctl),(62,False):(saved,),(0,False):tuple(range(low)),(0,True):tuple(range(high)),
         (35,False):(7,0,min(q,2),99,8,q,0,100),
         (35,True):(7,scratch_offset,scratch_length,101)*2,(99,True):(11,12)}
    for sa in SLOTS:mem[(sa,True)]=(0,0)+(88,)*16
    return mem
def pool_ok(mem):
    return ns['pool_ok'](ns['load'](mem,(1,False),0),ns['load'](mem,(62,False),0),
                         len(mem.get((0,False),())),len(mem.get((0,True),())),len(mem.get((1,False),())))
def slices(mem):
    top=ns['load'](mem,(1,False),0);saved=ns['load'](mem,(62,False),0)
    for tier in (0,1):
        count=ns['load'](mem,(1,False),36+tier);assert count<=2,'finite record census only'
        for i in range(count):
            off=ns['load'](mem,(35,bool(tier)),4*i+1);length=ns['load'](mem,(35,bool(tier)),4*i+2)
            if not ns['live'](top,saved,off,length)or(tier==0 and off>=P):return False
    return True
cases=[]
def check(name,value,kind='positive'):
    assert value,name;cases.append({'case':name,'passed':True,'kind':kind})
def compare(label,mem):
    actual=checked_ns['checked_reset'](mem);expected_result=reference(mem)
    check(label,actual==expected_result)
    return actual

with ns['pure']():
    author={'__name__':'retained_author_memory_model'};slot={};corrected={}
    exec(compile(law_raw,'retained law fixtures','exec'),author)
    exec(compile(slot_raw,'retained slot fixtures','exec'),slot)
    exec(compile(new,'corrected pool fixtures','exec'),corrected)
    prior_law=author['run_checks']();prior_slot=slot['run_checks'](author);new_result=corrected['run_checks'](author)
    check('author174_reproduced',prior_law['passed']==174)
    check('author135_reproduced',prior_slot['passed']==135)
    check('author495_reproduced_exactly',new_result==expected and new_result['passed']==495)
    for epoch in (0,L-1,L,M-1):
        for top,saved in [(0,M-1),(1,16),(16,0),(P,0),(P,16),(P+1,0),(P+7,5),(P+16,16)]:
            before=make(epoch,top,saved);assert pool_ok(before)and slices(before)
            after,events,error=compare(f'complete_event_stream:{epoch}:{top}:{saved}',before)
            q=top if top<P else saved
            check(f'final_pool_and_full_slices:{epoch}:{top}:{saved}',after is not None and error is None and
                  after[(1,False)][0]==after[(62,False)][0]==q and pool_ok(after)and slices(after)and after[(1,False)][37]==0 and
                  all(after[a]==before[a]for a in [(0,False),(0,True),(35,False),(35,True),(99,True)]))
            check(f'pure_counterpart:{epoch}:{top}:{saved}',after==ns['reset'](before,0))
            missing=dict(before);missing[(62,False)]=()
            _,_,error=compare(f'missing_PT0_exact_first_error:{epoch}:{top}:{saved}',missing)
            check(f'PT0_path_specific_guard:{epoch}:{top}:{saved}',error==('write'if top<P else'read',(62,False),0))
    for sa in SLOTS:
        for header in [(),(M-8,),(M-8,0)]:
            before=make(L,P+7,5);before[(sa,True)]=header
            after,events,error=compare(f'header_boundary:{sa}:{len(header)}',before)
            reads=[e for e in events if e[1]==(sa,True)]
            if len(header)<2:check(f'first_header1_without_count:{sa}:{len(header)}',error==('read',(sa,True),1)and reads==[('read',(sa,True),1)])
            else:check(f'zero_count_reads1then0_no_stores:{sa}',error is None and reads==[('read',(sa,True),1),('read',(sa,True),0)])
        for count,offset,length in [(4,M-2,18),(6,0,18),(8,0,17)]:
            before=make(L,7,3);before[(sa,True)]=((count-8)%M,offset)+(91,)*(length-2)
            compare(f'modular_or_partial_write:{sa}:{count}:{offset}:{length}',before)
    for length in (0,1,37,62):
        before=make(0,7,3);before[(1,False)]=before[(1,False)][:length]
        _,events,error=compare(f'missing_CTL62:{length}',before)
        check(f'CTL62_first_check:{length}',events==[('read',(1,False),62)]and error==events[0])
    before=make(0,P+7,5);after,_,_=reference(before)
    check('old_scratch_live_slice_invalidated',ns['live'](P+7,5,P,1)and not ns['live'](5,5,P,1),'counterexample')
    bad=dict(before);bad[(35,False)]=(7,P,1,99,8,0,0,100)
    check('persistent_offset_assumption_cannot_be_dropped',not slices(bad)and ns['live'](P+7,5,P,1),'counterexample')
    bad=make(0,P+7,17);after,_,_=reference(bad)
    check('initial_PoolOK_bound_is_necessary',not pool_ok(bad)and not pool_ok(after),'counterexample')
    ordinary=make(0,7,3)
    for sa in SLOTS:ordinary[(sa,True)]=()
    after,events,error=compare('ordinary_permits_all_missing_unvisited_slot_headers',ordinary)
    check('ordinary_has_no_slot_events',error is None and not any(e[1]in{(sa,True)for sa in SLOTS}for e in events))
    check('no_guarded_prohibited_operation_attempts',ns['DENIED']==[])

for path,row in list(PINS.items()):read(path,row['sha256'],row['bytes'])
write('author-fixture-reproduction-v2.json',{'prior_laws':prior_law,'prior_slots':prior_slot,'corrected_pool':new_result,
    'source_only':True,'proof_acceptance':False,'full_port_complete':False})
write('corrected-fixture-independent-results-v2.json',{'schema':'f9_pool_corrected_independent_fixtures_v2',
    'groups':len(cases),'passed':len(cases),'cases':cases,'counterexample_groups':sum(c['kind']=='counterexample'for c in cases),
    'checked_model_AST_changed_only_by_assignment_swap':True,'four_other_helper_ASTs_unchanged':True,
    'retained_Rocq_and_Lean_header_order_spans_verified':True,'input_pins_rehashed':647,
    'guarded_operation_attempts':ns['DENIED'],'scope':'Finite Python event-stream and predicate models, not actual AguaL/Rocq execution.',
    'source_only':True,'compiler_kernel_or_original_access':False,'proof_acceptance':False,'full_port_complete':False})
write('retained-input-pins-v2.json',{'schema':'f9_pool_corrected_independent_input_pins_v2','files':[PINS[p]for p in sorted(PINS)],
    'all_rehashed_unchanged':True,'source_only':True,'full_port_complete':False})
print(json.dumps({'groups':len(cases),'counterexamples':sum(c['kind']=='counterexample'for c in cases),
    'author495_and309_reproduced':True,'exact_model_delta_verified':True,'source_only':True,'full_port_complete':False}))
