"""Independent bounded full physical table checks; no actual interpreter or kernel."""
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

R=Path('/workspace/conleche-to-hol-rocq'); C='verification/cloud/'
D=C+'evidence/name-promotion-f9-scratch-reset-name-stores-independent-v1/'
A=C+'evidence/name-promotion-f9-scratch-reset-name-stores-source-v1/'
PINS={}
def read(path,sha=None):
    assert path.startswith(('rocq/',C)) and str(Path(path))==path and '..' not in Path(path).parts
    p=R/path; assert p.resolve()==p and p.is_file()
    raw=p.read_bytes(); row={'path':path,'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}
    if sha is not None: assert row['sha256']==sha,path
    if path in PINS: assert PINS[path]==row
    PINS[path]=row; return raw
def doc(path): return json.loads(read(path))
def write(name,data):
    with (R/(D+name)).open('x') as f: json.dump(data,f,indent=2,sort_keys=True); f.write('\n')
def entry(raw):
    return next(n for n in ast.parse(raw).body if isinstance(n,ast.FunctionDef) and n.name=='run_checks')

helper=read(C+'evidence/name-promotion-f9-scratch-reset-physical-laws-independent-v1/test_pure_models.py',
            'e7abe5cf57e12bf8158a598af1562ff5a4537037894aba0a5e7ed88e0cea4a2d')
names={'deny','audit','pure','load','put','clear','top_memory','reset'}
defs=[n for n in ast.parse(helper).body if isinstance(n,ast.FunctionDef) and n.name in names]
assert len(defs)==len(names)
M,E,L,P=1<<64,1<<32,1<<62,1<<40
SLOTS=(3,5,7,9,11,13,15,17,19,21,23,26,28,30,32,34,36,38,40)
COUNTS=(3,5,7,9,11,13,15,17,19,21,23,27,29,31,33,35,37,39,41)
guard={'contextlib':contextlib,'patch':patch,'builtins':builtins,'io':io,'os':os,'socket':socket,
       'subprocess':subprocess,'DENIED':[],'active':False,'M':M,'E':E,'L':L,'P':P,'SLOTS':SLOTS,'COUNTS':COUNTS}
exec(compile(ast.Module(body=defs,type_ignores=[]),'selected pure reviewed definitions','exec'),guard)
sys.addaudithook(guard['audit'])

law=C+'evidence/name-promotion-f9-scratch-reset-physical-laws-source-v1/'
slot=C+'evidence/name-promotion-f9-scratch-reset-physical-slots-source-v1/'
pool=C+'evidence/name-promotion-f9-scratch-reset-pool-composition-fixture-correction-v2/'
raw_law=read(law+'pure_fixtures.py','3834d35a31c6c52ce850c420523eda9473c9686252ee7192ca21e157a357e553')
raw_slot=read(slot+'pure_fixtures.py','efc9dbd8f5af2ed17366fa6d3fe9b8b1d62e3a2afb80696b457d30c8f59c533d')
raw_pool=read(pool+'pure_fixtures.py','40c210cc5b780a36895efcd95900f8e8d664d2a79968ac774ace5fb0f07f0ee8')
raw_current=read(A+'pure_fixtures.py','ec5c98c117755c686eedcfc78a4074eb3b5bac92fdef8e79627b1cc4c02d42cf')
expected=[doc(law+'fixture-results.json'),doc(slot+'fixture-results.json')['new_transcription_checks'],
          doc(pool+'fixture-results.json')['corrected_fixture'],doc(A+'fixture-results.json')['new_physical_table_transcription']]
checked_defs=[n for n in entry(raw_pool).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))
              and n.name in {'BoundsFailure','checked_reset'}]
assert len(checked_defs)==2
checked={'MOD':M,'LIMIT':L,'EPOCH':E,'POOL':P,'SLOTS':SLOTS,'COUNTS':COUNTS}
exec(compile(ast.Module(body=checked_defs,type_ignores=[]),'exact corrected pure checked model','exec'),checked)
# Expose only the original finite generator and helper definitions, before its test loop.
factory=copy.deepcopy(entry(raw_current)); factory.name='expose_finite_helpers'
factory.body=factory.body[:next(i for i,n in enumerate(factory.body) if isinstance(n,ast.For))]
exports=['make','stores','dropped','hash_key','home']
factory.body.append(ast.Return(value=ast.Dict(keys=[ast.Constant(x) for x in exports],values=[ast.Name(id=x,ctx=ast.Load()) for x in exports])))
factory_module=ast.fix_missing_locations(ast.Module(body=[factory],type_ignores=[]))
factory_ns={'copy':copy}; exec(compile(factory_module,'selected finite author generator','exec'),factory_ns)

SEED,PRIME,GOLDEN=14695981039346656037,1099511628211,11400714819323198485
# Independent fixed schemas: (record array, slot array, width, count address, tag).
SCHEMAS={'anon':(33,34,1,34,0),'str':(35,36,4,36,1),'num':(37,38,2,38,2)}
def word(x): return x & (M-1)
def rd(mem,a,i):
    row=mem.get(a,()); index=word(i)
    return row[index] if index<len(row) else 0
def fnv(values):
    h=SEED
    for x in values: h=word((h^word(x))*PRIME)
    return h
def home(h,n):
    z=word(h*GOLDEN); return ((z^(z>>32))*n)>>64
def decoded(raw,base): return 0 if raw<=base else word(raw-base)
def first(entries,key):
    for a,h in entries:
        if a==key: return h
    return None
def hash_record(mem,tier,kind,index):
    if kind=='anon': return SEED
    ra,_,width,_,_=SCHEMAS[kind]
    if kind=='str': return rd(mem,(ra,bool(tier)),width*index+3)
    return fnv([rd(mem,(ra,bool(tier)),width*index),rd(mem,(ra,bool(tier)),width*index+1)])
def record_matches(mem,tier,kind,index,key):
    if kind=='anon': return key is None
    ra,_,width,_,_=SCHEMAS[kind]
    fields=[rd(mem,(ra,bool(tier)),width*index+i) for i in range(width)]
    if kind=='num': return tuple(fields)==key
    parent,off,size,stored=fields
    assert size<=16,'finite fixture census only, not a theorem premise'
    payload=tuple(rd(mem,(0,bool((word(off+i)>>40)&1)),word(off+i)%P) for i in range(size))
    return key==(parent,payload) and stored==fnv(list(payload)+[parent])
def physical_stores(mem,graph):
    """Finite specialization of exact NameObserved/StoreRelation, with total default reads.

    Forward lookup forces canonical narrow handles, so backward lookup reduces to
    membership of every first-entry key in nodes. Derived is intentionally absent
    from the existing physical relation. Word domains and finite census are fixed
    by these test inputs; this is not a generic theorem decision procedure.
    """
    if (rd(mem,(1,False),1)!=0)!=graph['on'] or rd(mem,(1,False),62)>=L+E: return False
    for tier in (0,1):
        for kind,(ra,sa,width,ca,tag) in SCHEMAS.items():
            table=graph['tiers'][tier][kind]; nodes=table['nodes']; entries=table['entries']
            if ca+2>len(mem.get((1,False),())): return False
            n=word(rd(mem,(sa,bool(tier)),0)+8); off=rd(mem,(sa,bool(tier)),1)
            length=len(mem.get((sa,bool(tier)),()))
            if length>=1<<61 or n<8 or n%8 or 2+off+2*n>length or (tier==0 and off!=0): return False
            assert n<=32 and len(nodes)<=8,'finite fixture census only'
            count=rd(mem,(1,False),ca+tier)
            if count!=len(nodes) or count>1<<26 or width*count>len(mem.get((ra,bool(tier)),())): return False
            for i,key in enumerate(nodes):
                if not record_matches(mem,tier,kind,i,key): return False
                if first(entries,key)!=tier*(1<<31)+tag*(1<<26)+i: return False
            # Any absent key with a first map entry violates the exact backward clause.
            if any(key not in nodes for key,_ in entries): return False
            base=word(rd(mem,(1,False),62)*tier)
            vals=[decoded(rd(mem,(sa,bool(tier)),off+2+2*j),base) for j in range(n)]
            keys=[rd(mem,(sa,bool(tier)),off+3+2*j) for j in range(n)]
            if any(v>count for v in vals): return False
            for j,v in enumerate(vals):
                if v and keys[j]!=(0 if kind=='anon' else hash_record(mem,tier,kind,v-1)): return False
            for i in range(count):
                start=home(hash_record(mem,tier,kind,i),n); hit=False
                for distance in range(n):
                    v=vals[(start+distance)%n]
                    if v==i+1: hit=True; break
                    if v==0: break
                # Walking is periodic; a witness beyond n cannot repair a missing
                # target in the first complete cycle. n>=8 excludes division by zero.
                if not hit: return False
    return True
def change(mem,array,index,value):
    out=dict(mem); xs=list(mem[array]); xs[index]=value; out[array]=tuple(xs); return out
def drop(graph):
    return {'on':False,'tiers':{0:copy.deepcopy(graph['tiers'][0]),1:{k:{'nodes':(),'derived':(),'entries':()} for k in SCHEMAS}}}
CASES=[]; COUNTEREXAMPLES=[]
def check(name,condition,kind='positive'):
    assert condition,name; CASES.append({'case':name,'passed':True,'kind':kind})

with guard['pure']():
    model={'__name__':'supplied_pure_model'}; slots={}; pools={}; current={}
    for raw,namespace in [(raw_law,model),(raw_slot,slots),(raw_pool,pools),(raw_current,current)]:
        exec(compile(raw,'retained pure source','exec'),namespace)
    replay=[model['run_checks'](),slots['run_checks'](model),pools['run_checks'](model),current['run_checks'](model,checked['checked_reset'])]
    for count,actual,wanted in zip((174,135,495,160),replay,expected):
        check('exact_author_reproduction_'+str(count),actual==wanted and actual['passed']==count)
    factory=factory_ns['expose_finite_helpers'](model,checked['checked_reset'])
    for epoch in (0,1,L-1,L,L+E-1):
        for on in (False,True):
            for shifted in (False,True):
                label=f'{epoch}:{on}:{shifted}'
                mem,graph=factory['make'](epoch,on,shifted); final_graph=drop(graph)
                check('initial_full_relation:'+label,physical_stores(mem,graph) and factory['stores'](mem,graph))
                after,events,error=checked['checked_reset'](mem)
                check('checked_and_pure_memory_agree:'+label,error is None and after==guard['reset'](mem,0))
                check('dropped_full_relation:'+label,physical_stores(after,final_graph) and factory['stores'](after,final_graph))
                check('exact_graph_columns:'+label,final_graph==factory['dropped'](graph) and final_graph['tiers'][0]==graph['tiers'][0])
                check('old_nonempty_graph_refused:'+label,not physical_stores(after,graph),'refusal')
                check('all_six_record_arrays_and_two_pool_arrays_framed:'+label,all(after[a]==mem[a] for a in [(ra,t) for ra in (33,35,37) for t in (False,True)]+[(0,False),(0,True)]))
                nums=graph['tiers'][0]['num']['nodes']; h0=fnv(nums[0]); h1=fnv(nums[1])
                check('distinct_numeric_keys_real_fnv_collision:'+label,nums[0]!=nums[1] and h0==h1)
                bad=copy.deepcopy(final_graph); tb=bad['tiers'][0]['num']; tb['entries']=((nums[0],2*(1<<26)),(nums[1],2*(1<<26)))
                check('collision_does_not_equate_keys:'+label,not physical_stores(after,bad),'refusal')
                bad=copy.deepcopy(final_graph); tb=bad['tiers'][0]['num']; tb['entries']=tb['entries']+(((77,88),2*(1<<26)),)
                check('orphan_backward_map_entry_refused:'+label,not physical_stores(after,bad),'refusal')
                check('stored_string_hash_refused:'+label,not physical_stores(change(after,(35,False),3,after[(35,False)][3]^1),final_graph),'refusal')
                check('numeric_record_corruption_refused:'+label,not physical_stores(change(after,(37,False),0,23),final_graph),'refusal')
                check('observed_flag_mismatch_refused:'+label,not physical_stores(change(after,(1,False),1,1),final_graph),'refusal')
                check('scratch_count_mismatch_refused:'+label,not physical_stores(change(after,(1,False),35,1),final_graph),'refusal')
                check('epoch_upper_bound_refused:'+label,not physical_stores(change(after,(1,False),62,L+E),final_graph),'refusal')
                check('persistent_nonzero_slot_offset_refused:'+label,not physical_stores(change(after,(34,False),1,1),final_graph),'refusal')
                # The colliding second numeric key requires a nonzero first probe.
                start=home(h0,8)
                check('broken_collision_probe_chain_refused:'+label,not physical_stores(change(after,(38,False),2+2*start,0),final_graph),'refusal')
                check('occupied_fingerprint_refused:'+label,not physical_stores(change(after,(38,False),3+2*start,h0^1),final_graph),'refusal')
                free=next(j for j in range(8) if rd(after,(38,False),2+2*j)==0)
                check('free_slot_key_unconstrained:'+label,physical_stores(change(after,(38,False),3+2*free,M-1),final_graph))
                bad=copy.deepcopy(final_graph)
                for tb in bad['tiers'][0].values(): tb['derived']=(999,888,777,666,555)
                check('physical_relation_does_not_check_derived_columns:'+label,physical_stores(after,bad))
                bad=copy.deepcopy(final_graph); tb=bad['tiers'][0]['num']; tb['entries']+=((nums[0],M-1),)
                check('shadowed_entry_preserved_without_overrestricting_find:'+label,physical_stores(after,bad) and drop(bad)['tiers'][0]==bad['tiers'][0])
                if epoch<L:
                    off=after[(38,True)][1]; raw=after[(38,True)][off+2+2*start]
                    check('ordinary_reset_may_retain_nonzero_stale_raw_slot:'+label,raw>0 and decoded(raw,after[(1,False)][62])==0)
                else:
                    check('wrap_branch_scrubs_named_slot_bodies:'+label,all(all(x==0 for x in after[(sa,True)][after[(sa,True)][1]+2:]) for sa in (34,36,38)))
    mem,graph=factory['make'](0,False,False)
    short=dict(mem); short[(1,False)]=short[(1,False)][:40]
    out,events,error=checked['checked_reset'](short)
    check('NameStores_alone_does_not_supply_CTL62_access',physical_stores(short,graph) and out is None and error==('read',(1,False),62),'counterexample')
    COUNTEREXAMPLES.append({'case':'NameStores_alone_does_not_supply_CTL62_access','CTL_length':40,'first_checked_failure':error,'source_scope':'finite default-read specialization; the theorem derives the guard from successful invoke'})
    missing=dict(mem); missing[(62,False)]=()
    out,events,error=checked['checked_reset'](missing)
    check('NameStores_alone_does_not_supply_PT0_access',physical_stores(missing,graph) and out is None and error==('read',(62,False),0),'counterexample')
    check('pure_NameStores_memory_result_needs_no_PT0_existence',physical_stores(guard['reset'](missing,0),drop(graph)))
    COUNTEREXAMPLES.append({'case':'NameStores_alone_does_not_supply_PT0_access','PT0_length':0,'first_checked_failure':error,'source_scope':'finite model only; no invocation totality claimed'})
    # Concrete aliasing in the projection is compatible with drop commutation;
    # this is deliberately not numeric Nat/word injectivity or NWF acceptance.
    def project_numeric_table(tb):
        return {'nodes':tuple((p,word(n)) for p,n in tb['nodes']),'derived':tb['derived'],
                'entries':tuple(((p,word(n)),h) for (p,n),h in tb['entries'])}
    logical={'nodes':((0,7),(0,7+M)),'derived':(1,2,3),'entries':(((0,7),0),((0,7+M),1))}
    projected=project_numeric_table(logical)
    check('unbounded_nat_projection_can_alias_without_a_new_injectivity_claim',logical['nodes'][0]!=logical['nodes'][1] and projected['nodes'][0]==projected['nodes'][1],'counterexample')
    for on in (False,True):
        physical={'on':on,'tiers':{0:{'num':project_numeric_table(logical)},1:{'num':project_numeric_table(logical)}}}
        projected_drop={'on':False,'tiers':{0:{'num':project_numeric_table(logical)},1:{'num':project_numeric_table({'nodes':(),'derived':(),'entries':()})}}}
        check('drop_projection_commutes_on_numeric_table:'+str(on),projected_drop=={'on':False,'tiers':{0:physical['tiers'][0],1:{'num':{'nodes':(),'derived':(),'entries':()}}}})
    COUNTEREXAMPLES.append({'case':'unbounded_nat_projection_can_alias','different_Nats':[7,7+M],'same_word':7,'source_scope':'no NWF or numeric bound theorem is inferred'})
assert not guard['DENIED'],guard['DENIED']
for path,row in list(PINS.items()): read(path,row['sha256'])
flags={'source_only':True,'actual_interpreter_compiler_kernel_or_original_access':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
write('finite-table-results-v1.json',{'schema':'f9_name_stores_independent_finite_tables_v1','checks':len(CASES),'case_names':CASES,
    'reproduced_prior_cases':804,'reproduced_new_author_cases':160,'author_results_exactly_equal':True,
    'positive':sum(c['kind']=='positive' for c in CASES),'refusal':sum(c['kind']=='refusal' for c in CASES),
    'counterexample':sum(c['kind']=='counterexample' for c in CASES),'denied_operations':guard['DENIED'],
    'independent_predicate_scope':'bounded finite specialization, not a total decision procedure or a Rocq proof',**flags})
write('scope-counterexamples-v1.json',{'counterexamples':COUNTEREXAMPLES,**flags})
write('fixture-input-pins-v1.json',{'files':[PINS[p] for p in sorted(PINS)],**flags})
print(json.dumps({'checks':len(CASES),'author_reproduced':964,'positive':sum(c['kind']=='positive' for c in CASES),
    'refusal':sum(c['kind']=='refusal' for c in CASES),'counterexample':sum(c['kind']=='counterexample' for c in CASES),**flags},sort_keys=True))
