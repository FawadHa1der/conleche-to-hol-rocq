"""Independent bounded denotation composition checks, never full NWF or actual calls."""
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
D=C+'evidence/name-promotion-f9-scratch-reset-typed-sequence-independent-v1/'
A=C+'evidence/name-promotion-f9-scratch-reset-typed-sequence-source-v1/'
PINS={}
def read(path,sha=None):
    assert path.startswith(('rocq/',C)) and str(Path(path))==path and '..' not in Path(path).parts
    p=R/path;assert p.resolve()==p and p.is_file()
    raw=p.read_bytes();row={'path':path,'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}
    if sha is not None:assert row['sha256']==sha,path
    if path in PINS:assert PINS[path]==row
    PINS[path]=row;return raw
def doc(path):return json.loads(read(path))
def write(name,data):
    with(R/(D+name)).open('x')as f:json.dump(data,f,indent=2,sort_keys=True,allow_nan=False);f.write('\n')
def normalized(x):return json.loads(json.dumps(x))

helper=read(C+'evidence/name-promotion-f9-scratch-reset-physical-laws-independent-v1/test_pure_models.py',
 'e7abe5cf57e12bf8158a598af1562ff5a4537037894aba0a5e7ed88e0cea4a2d')
names={'deny','audit','pure'}
defs=[n for n in ast.parse(helper).body if isinstance(n,ast.FunctionDef) and n.name in names];assert len(defs)==3
guard={'contextlib':contextlib,'patch':patch,'builtins':builtins,'io':io,'os':os,'socket':socket,
       'subprocess':subprocess,'DENIED':[],'active':False}
exec(compile(ast.Module(body=defs,type_ignores=[]),'exact pure source guard','exec'),guard)
sys.addaudithook(guard['audit'])
law=C+'evidence/name-promotion-f9-scratch-reset-physical-laws-source-v1/'
slot=C+'evidence/name-promotion-f9-scratch-reset-physical-slots-source-v1/'
pool=C+'evidence/name-promotion-f9-scratch-reset-pool-composition-fixture-correction-v2/'
physical=C+'evidence/name-promotion-f9-scratch-reset-name-stores-source-v1/'
sources=[read(law+'pure_fixtures.py','3834d35a31c6c52ce850c420523eda9473c9686252ee7192ca21e157a357e553'),
 read(slot+'pure_fixtures.py','efc9dbd8f5af2ed17366fa6d3fe9b8b1d62e3a2afb80696b457d30c8f59c533d'),
 read(pool+'pure_fixtures.py','40c210cc5b780a36895efcd95900f8e8d664d2a79968ac774ace5fb0f07f0ee8'),
 read(physical+'pure_fixtures.py','ec5c98c117755c686eedcfc78a4074eb3b5bac92fdef8e79627b1cc4c02d42cf'),
 read(A+'pure_fixtures.py','5555c2723224bb2892bd184538bed799b242dbc5eaa8b1f2c8074a4e4251e1a9')]
expected=[doc(law+'fixture-results.json'),doc(slot+'fixture-results.json')['new_transcription_checks'],
 doc(pool+'fixture-results.json')['corrected_fixture'],doc(physical+'fixture-results.json')['new_physical_table_transcription'],
 doc(A+'fixture-results.json')['new_fragments']]
entry=next(n for n in ast.parse(sources[2]).body if isinstance(n,ast.FunctionDef) and n.name=='run_checks')
selected=[n for n in entry.body if isinstance(n,(ast.FunctionDef,ast.ClassDef)) and n.name in {'BoundsFailure','checked_reset'}]
assert len(selected)==2

MOD=1<<64;HM=1<<32
def encode(h):
    persistent,tag,index=h
    assert 0<=tag<16 and 0<=index<1<<26
    return (not persistent)*(1<<31)+tag*(1<<26)+index
def rview(st,w):
    # Raw graph viewing rejects out-of-handle-range words. All typed test handles
    # are encoded canonical words; no arbitrary raw-word equality is inferred.
    if not 0<=w<HM or w&(1<<30):return None
    tag=(w>>26)&15;index=w&((1<<26)-1);persistent=(w>>31)==0
    if tag not in (0,1,2) or (not persistent and not st['on']):return None
    table=st['p' if persistent else 's'][tag]
    if index>=len(table):return None
    if tag==0:return (0,)
    parent,payload=table[index];return tag,encode(parent),payload
def rdenote(st,fuel,w):
    # Iterative descent and reversed constructor stack, independent of the
    # author's recursive option evaluator. Fuel decreases for every node.
    stack=[]
    for _ in range(fuel):
        node=rview(st,w)
        if node is None:return None
        if node[0]==0:
            answer=('anon',)
            for tag,payload in reversed(stack):answer=('str' if tag==1 else 'num',answer,payload)
            return answer
        stack.append((node[0],node[2]));w=node[1]
    return None
def count(st):return sum(map(len,st['p']))+sum(map(len,st['s']))
def canonical(st,h):return rdenote(st,count(st)+1,encode(h))
def empty():return {'p':[[],[],[]],'s':[[],[],[]],'on':True}
def append(st,persistent,tag,row):
    rows=st['p' if persistent else 's'][tag];h=(persistent,tag,len(rows));rows.append(row);return h
def dropped(st):return {'p':copy.deepcopy(st['p']),'s':[[],[],[]],'on':False}
def projected(st):
    out=copy.deepcopy(st)
    for side in ('p','s'):out[side][2]=[(h,n%MOD) for h,n in out[side][2]]
    return out
def live_handles(st):
    return [(side=='p',tag,i) for side in ('p','s') for tag,table in enumerate(st[side])
            for i in range(len(table)) if side=='p' or st['on']]
def fragment_shape(st):
    # Only finite child liveness, acyclicity, persistent-child lifetime and
    # scratch-off emptiness are tested here, never the 11/12 full clause set.
    if not st['on'] and any(st['s']):return False
    for h in live_handles(st):
        w=encode(h);seen=set()
        while True:
            if w in seen:return False
            seen.add(w);node=rview(st,w)
            if node is None:return False
            if node[0]==0:break
            if w<1<<31 and node[1]>=1<<31:return False
            w=node[1]
    return True
def extend_fragment(st,h):
    """Own iterative rebuilding/interning of a finite chain, not nPromoteChecked."""
    out=copy.deepcopy(st);pending=[];seen=set();current=h
    while not current[0]:
        w=encode(current);assert w not in seen;seen.add(w);node=rview(out,w);assert node is not None
        if node[0]==0:
            current=(True,0,0)
            if not out['p'][0]:out['p'][0].append(None)
            break
        tag=node[0];row=out['s'][tag][current[2]];pending.append((tag,row[1]));current=row[0]
    for tag,payload in reversed(pending):
        row=(current,payload)
        try:index=out['p'][tag].index(row)
        except ValueError:index=len(out['p'][tag]);out['p'][tag].append(row)
        current=(True,tag,index)
    return out,current
def build(pd,sd,variant):
    st=empty();root=append(st,pd>0,0,None);h=root
    for i in range(max(0,pd-1)):
        tag=1+(variant+i)%2;payload=(0,65,194,162) if tag==1 else MOD-1-i
        h=append(st,True,tag,(h,payload))
    for i in range(sd):
        tag=1+(variant+i+1)%2;payload=(97,0,i) if tag==1 else 11+i
        h=append(st,False,tag,(h,payload))
    append(st,False,2,(root,MOD-19))  # Unrelated live row is counted but not promoted.
    return st,h
CASES=[];WITNESSES=[];FUELS=[]
def check(name,condition,kind='positive'):
    assert condition,name;CASES.append({'case':name,'kind':kind,'passed':True})

with guard['pure']():
    spaces=[{} for _ in sources]
    for raw,ns in zip(sources,spaces):exec(compile(raw,'retained finite fixture source','exec'),ns)
    model,slots,pools,names,author=spaces
    checked={k:model[k] for k in ('MOD','LIMIT','EPOCH','POOL','SLOTS','COUNTS')}
    exec(compile(ast.Module(body=selected,type_ignores=[]),'exact selected corrected checked model','exec'),checked)
    replay=[model['run_checks'](),slots['run_checks'](model),pools['run_checks'](model),
            names['run_checks'](model,checked['checked_reset']),author['run_checks']()]
    for amount,actual,wanted in zip((174,135,495,160,104),replay,expected):
        check('exact_author_cases_'+str(amount),actual['passed']==amount and normalized(actual)==wanted)
    for pd in range(6):
        for sd in range(5):
            for variant in range(3):
                before,h=build(pd,sd,variant);label=f'{pd}:{sd}:{variant}';reset=dropped(before)
                check('bounded_structural_fragment:'+label,fragment_shape(before) and fragment_shape(reset))
                handles=live_handles(before)+[(True,tag,i) for tag in (0,1,2,3) for i in (0,8)]
                check('independent_views_and_all_bounded_fuels:'+label,all(
                    canonical(before,x)==author['denote'](before,x) and all(
                        rdenote(before,f,encode(x))==author['denote_aux'](before,f,x)
                        for f in range(count(before)+3)) for x in handles))
                check('pure_reset_all_persistent_optional:'+label,all(canonical(reset,x)==canonical(before,x)
                    for x in handles if x[0]))
                after,result=extend_fragment(before,h);author_after=author['clone'](before)
                author_result=author['promote_fragment'](author_after,h)
                check('independent_fragment_extension:'+label,after==author_after and result==author_result)
                final=dropped(after);meaning=canonical(before,h)
                check('nonempty_promoted_result_after_drop:'+label,result[0] and meaning is not None and canonical(final,result)==meaning)
                check('only_initial_live_persistent_sequence_handles:'+label,all(canonical(final,old)==canonical(before,old)
                    for old in live_handles(before) if old[0]))
                check('each_store_canonical_fuel_projection:'+label,canonical(projected(before),h)==meaning and canonical(projected(final),result)==meaning)
                check('final_structural_fragment_and_exact_persistent_tables:'+label,fragment_shape(final) and final['p']==after['p'])
                check('scratch_handles_invalidated:'+label,all(canonical(final,x) is None for x in live_handles(before) if not x[0]))
                FUELS.append({'initial':count(before)+1,'middle':count(after)+1,'final':count(final)+1})
    st=empty();root=append(st,True,0,None);source=append(st,False,2,(root,7));absent=(True,2,0)
    after,result=extend_fragment(st,source);final=dropped(after)
    check('absent_old_persistent_is_not_a_sequence_preservation_case',canonical(st,absent) is None and result==absent and canonical(final,absent) is not None,'counterexample')
    WITNESSES.append({'case':'old_absent_persistent_handle','before':canonical(st,absent),'after':canonical(final,absent),'initial_live':False})
    check('pure_reset_still_preserves_that_absent_handle',canonical(dropped(st),absent)==canonical(st,absent))
    # A historical memo entry with a scratch key cannot remain sound after drop.
    check('historical_memo_key_liveness_lost_after_reset',rview(after,encode(source)) is not None and rview(final,encode(source)) is None and canonical(after,source)==canonical(after,result),'counterexample')
    WITNESSES.append({'case':'historical_memo_key_liveness','scratch_key':source,'middle_live':True,'final_live':False,'scope':'liveness fragment only; no physical memo bytes are modeled'})
    bad=empty();sr=append(bad,False,0,None);child=append(bad,True,2,(sr,9))
    check('missing_persistent_child_lifetime_breaks_reset_meaning',not fragment_shape(bad) and canonical(bad,child) is not None and canonical(dropped(bad),child) is None,'counterexample')
    WITNESSES.append({'case':'persistent_child_depends_on_scratch','before':canonical(bad,child),'after':canonical(dropped(bad),child)})
    cycle=empty();x=append(cycle,True,2,((True,2,0),1))
    check('mere_liveness_does_not_supply_nonempty_meaning',rview(cycle,encode(x)) is not None and not fragment_shape(cycle) and canonical(cycle,x) is None,'counterexample')
    WITNESSES.append({'case':'live_cycle_without_rank','live':True,'canonical_meaning':None})
    for n in (0,1,MOD-1,MOD,MOD+7,2*MOD+1):
        st=empty();r=append(st,True,0,None);x=append(st,True,2,(r,n))
        check('numeric_projection_bound:'+str(n),(canonical(st,x)==canonical(projected(st),x))==(n<MOD), 'refusal' if n>=MOD else 'positive')
    # Large raw word is not an encode result; truncating it silently would lose
    # the explicit U w<hmodulus premise of the separate raw-word readback law.
    st=empty();r=append(st,True,0,None)
    check('raw_word_range_must_not_be_silently_truncated',rview(st,HM+encode(r)) is None and rview(st,(HM+encode(r))%HM) is not None,'counterexample')
    WITNESSES.append({'case':'noncanonical_raw_word','word':HM,'truncated_word':0})
    for w in (1<<30,(1<<31)+(1<<30),3<<26,15<<26):
        check('non_name_handle_absent:'+str(w),rview(st,w) is None,'refusal')
    closed=copy.deepcopy(after);closed['on']=False
    check('closed_scratch_rows_count_without_becoming_live',count(closed)>count(dropped(closed)) and all(
        rview(closed,encode(x)) is None for x in live_handles(after) if not x[0]) and not fragment_shape(closed),'counterexample')
    WITNESSES.append({'case':'closed_nonempty_scratch','initial_count':count(closed),'dropped_count':count(dropped(closed)),'transient_scratch_off_clause_satisfied':False})
    check('canonical_fuels_are_not_assumed_equal',any(x['initial']!=x['final'] for x in FUELS) and any(x['middle']!=x['final'] for x in FUELS))
    check('zero_and_insufficient_fuel_not_nonvacuous',rdenote(after,0,encode(result)) is None and rdenote(after,1,encode(result)) is None and canonical(final,result) is not None,'counterexample')
    WITNESSES.append({'case':'insufficient_denotation_fuel','supplied_fuel':1,'result_meaning':None,'canonical_final_meaning':canonical(final,result)})
assert not guard['DENIED']
for path,row in list(PINS.items()):read(path,row['sha256'])
flags={'source_only':True,'full_NWF_or_physical_NameStores_modeled':False,'actual_promotion_or_reset_calls_modeled':False,
       'compiler_kernel_runtime_or_original_access':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
write('semantic-fragment-results-v1.json',{'schema':'f9_typed_sequence_independent_semantic_fragments_v1',
    'checks':len(CASES),'positive':sum(x['kind']=='positive' for x in CASES),'refusal':sum(x['kind']=='refusal' for x in CASES),
    'counterexample':sum(x['kind']=='counterexample' for x in CASES),'cases':CASES,'author_cases_exactly_reproduced':[174,135,495,160,104],
    'canonical_fuel_rows':FUELS,'prohibited_operations':guard['DENIED'],**flags})
write('scope-witnesses-v1.json',{'witnesses':WITNESSES,**flags})
write('fixture-input-pins-v1.json',{'files':[PINS[p] for p in sorted(PINS)],**flags})
print(json.dumps({'checks':len(CASES),'positive':sum(x['kind']=='positive' for x in CASES),
    'refusal':sum(x['kind']=='refusal' for x in CASES),'counterexample':sum(x['kind']=='counterexample' for x in CASES),
    'author_cases_exactly_reproduced':1068,**flags},sort_keys=True))
