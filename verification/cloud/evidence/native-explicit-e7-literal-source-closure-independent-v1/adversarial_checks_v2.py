"""Independent in-memory adversarial checks for E7's literal source boundary."""
import ast
import builtins
import collections
import contextlib
import copy
import dataclasses
import hashlib
import io
import json
import math
import os
from pathlib import Path
import re
import socket
import stat
import subprocess
import sys
import tomllib
import types
from unittest.mock import patch
import zlib

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT/'verification/cloud'
OUT = Path(__file__).resolve().parent
raw_review = (OUT/'review_closure.py').read_bytes()
raw_core = (C/'native_helper_semantics_core_v2.py').read_bytes()
raw_model = (C/'native_explicit_e7_private_requirements_v1.py').read_bytes()
raw_catalog = (C/'native_helper_artifact_contract_v2.py').read_bytes()
frontier_raw = (C/'evidence/native-explicit-e7-source-design-v18/source-frontier.json').read_bytes()
load_pins = json.loads((OUT/'input-pins.json').read_bytes())['files']
for path,raw in [(OUT/'review_closure.py',raw_review),(C/'native_helper_semantics_core_v2.py',raw_core),
    (C/'native_explicit_e7_private_requirements_v1.py',raw_model),(C/'native_helper_artifact_contract_v2.py',raw_catalog),
    (C/'evidence/native-explicit-e7-source-design-v18/source-frontier.json',frontier_raw)]:
    assert hashlib.sha256(raw).hexdigest() == load_pins[str(path)]['sha256']

def load(name, raw):
    module=types.ModuleType(name); module.__file__='<pure retained-source fixture>'
    sys.modules[name]=module; exec(compile(raw,module.__file__,'exec'),module.__dict__); return module

DENIED=[]
def deny(*args,**kwargs): DENIED.append('side effect'); raise RuntimeError('pure fixtures forbid IO')
results=[]
def check(label, operation, refused=False):
    try:
        value=operation()
        assert not refused and value is not False, 'unexpected success or failed predicate'
        results.append(dict(label=label,passed=True,expected='positive'))
    except (ValueError,TypeError,UnicodeError,zlib.error) as error:
        results.append(dict(label=label,passed=refused,expected='refusal' if refused else 'positive',
            detail=type(error).__name__+': '+str(error)))
    except Exception as error:
        results.append(dict(label=label,passed=False,expected='refusal' if refused else 'positive',
            detail=type(error).__name__+': '+str(error)))

def same_typed(a,b):
    if type(a) is not type(b): return False
    if type(a) is dict: return set(a)==set(b) and all(same_typed(a[k],b[k]) for k in a)
    if type(a) is list: return len(a)==len(b) and all(same_typed(x,y) for x,y in zip(a,b))
    return a==b

def gzip_bytes(raw):
    z=zlib.compressobj(wbits=16+zlib.MAX_WBITS);return z.compress(raw)+z.flush()

with contextlib.ExitStack() as stack:
    for name in ['builtins.open','io.open','os.open','os.stat','os.lstat','os.listdir','os.scandir',
        'os.walk','os.readlink','os.mkdir','os.makedirs','os.unlink','os.rename','os.replace',
        'os.system','subprocess.Popen','subprocess.run','socket.socket','socket.create_connection']:
        stack.enter_context(patch(name,side_effect=deny))
    selected_names={"require","strict","decode_inventory","imports","check_graph","check_private"}
    review_tree=ast.parse(raw_review)
    selected=[node for node in review_tree.body if isinstance(node,ast.FunctionDef) and node.name in selected_names]
    assert {node.name for node in selected}==selected_names
    review=types.ModuleType("independent_e7_review_definitions")
    review.__dict__.update(json=json,zlib=zlib,ROOT_NAME="NativeExplicitAuditV1")
    exec(compile(ast.Module(body=selected,type_ignores=[]),"six exact pure helper ASTs","exec"),review.__dict__)
    core=load('independent_e7_core_adversarial',raw_core)
    model=load('independent_e7_private_adversarial',raw_model)
    cat=load('independent_e7_catalog_adversarial',raw_catalog)
    frontier=review.strict(frontier_raw)
    def parse(raw):
        header=core.parse_header(raw); rows=review.imports(header)
        model.validate_source_header(header.is_module,rows);return header,rows
    check('empty source implicit Init pair',lambda: parse(b'')[1]==[
        dict(name='Init',exported=True,meta=False,all=False),dict(name='Init',exported=True,meta=True,all=False)])
    check('prelude removes both implicit imports',lambda: parse(b'module\nprelude\nimport A\n')[1]==[dict(name='A',exported=False,meta=False,all=False)])
    check('module ordinary nested comments and CRLF',lambda: parse(b' /- a /- nested -/ z -/\r\nmodule\r\npublic meta import A.B\r\n')[1][-1]==dict(name='A.B',exported=True,meta=True,all=False))
    check('line comment at EOF',lambda: len(parse(b'module\n-- no import')[1])==2)
    check('separate public and private-all imports preserve duplicates',lambda: parse(b'module\nprelude\npublic import A\nimport all A\n')[1]==[
        dict(name='A',exported=True,meta=False,all=False),dict(name='A',exported=False,meta=False,all=True)])
    check('documentation command terminates literal header',lambda: len(parse(b'module\n/-! command -/\nimport Hidden\n')[1])==2)
    check('declaration body imports not scanned',lambda: len(parse(b'module\ndef s := "import Fake"\n')[1])==2)
    check('public def prefix backtracks as command',lambda: len(parse(b'module\npublic def f := 1\n')[1])==2)
    bad_headers=[b'\xef\xbb\xbfmodule\n',b'\tmodule\n',b'module\nimport\tA\n',
        'module\u00a0import A\n'.encode(),b'moduleX\n',b'module\nimportA\n',b'module\npreludeX\n',
        b'/-/ ambiguous -/\nmodule\n',b'/- unterminated',b'module\nimport A..B\n',
        b'module\nimport 1A\n','module\nimport «A»\n'.encode(),b'module\nimport A;\n',
        b'module\nimport A/B\n',b'\xff',b'public import A\n',b'meta import A\n',b'import all A\n',
        b'module\npublic import all A\n',b'module\npublic meta import all A\n']
    for i,raw in enumerate(bad_headers):check('unsupported header '+str(i),lambda raw=raw:parse(raw),True)
    check('string input cannot replace raw bytes',lambda:parse('module\n'),True)
    fast=core.parse_header(b'module\npublic import all A\n')
    check('frozen fast subset is wider than additional frontend guard',lambda: fast.imports[-1].exported and fast.imports[-1].all)
    check('E7 public-all guard remains separate',lambda:model.validate_source_header(True,review.imports(fast)),True)
    for key in ('exported','meta','all'):
        for bad in (0,1,None,'false'):
            row=dict(name='A',exported=False,meta=False,all=False);row[key]=bad
            check('source flag type '+key+':'+repr(bad),lambda row=row:model.validate_source_header(True,[row]),True)
    for bad in (0,1,None,'module'):
        check('module header type '+repr(bad),lambda bad=bad:model.validate_source_header(bad,[]),True)
    for bad in ({'name':'A','exported':False,'meta':False},dict(name='A',exported=False,meta=False,all=False,extra=False)):
        check('closed source import shape '+str(len(bad)),lambda bad=bad:model.validate_source_header(True,[bad]),True)
    for meta in (False,True):
        parent=model.root_state(False);parent['needsIRTrans']=meta
        for exported in (False,True):
            for edge_meta in (False,True):
                for all_ in (False,True):
                    edge=dict(isExported=exported,isMeta=edge_meta,importAll=all_)
                    expected=dict(importAll=True,isExported=False,needsData=True,needsIRTrans=meta or edge_meta,needsIR=True,irPhases='all')
                    check('private formula '+str((meta,exported,edge_meta,all_)),lambda parent=parent,edge=edge,expected=expected:same_typed(model.private_import_step(parent,edge),expected))
    for bad in (True,0,1,None,'false'):
        check('nonmodule root required '+repr(bad),lambda bad=bad:model.root_state(bad),True)
    for bad in (True,0,1,None,'false'):
        check('frontend lane not leanir '+repr(bad),lambda bad=bad:model.root_state(False,bad),True)
    for key in ('importAll','isExported','needsData','needsIRTrans'):
        for bad in (0,1,None):
            parent=model.root_state(False);parent[key]=bad
            check('parent primitive Bool '+key+':'+repr(bad),lambda parent=parent:model.private_import_step(parent,dict(isExported=False,isMeta=False,importAll=False)),True)
    for key in ('isExported','isMeta','importAll'):
        for bad in (0,1,None):
            edge=dict(isExported=False,isMeta=False,importAll=False);edge[key]=bad
            check('edge primitive Bool '+key+':'+repr(bad),lambda edge=edge:model.private_import_step(model.root_state(False),edge),True)
    for key,value in [('importAll',False),('needsData',False),('isExported',True)]:
        parent=model.root_state(False);parent[key]=value
        check('private invariant '+key,lambda parent=parent:model.private_import_step(parent,dict(isExported=False,isMeta=False,importAll=False)),True)
    def imp(name,meta=False):return dict(name=name,exported=False,meta=meta,all=False)
    def graph(rows,meta):
        nodes={name:dict(ordered_imports=imps,needsIRTrans=name in meta) for name,imps in rows.items()}
        edges=[dict(**entry,**{'from':name,'index':i}) for name,imps in rows.items() for i,entry in enumerate(imps)]
        return nodes,edges
    nodes,edges=graph({'R':[imp('A'),imp('B',True)],'A':[imp('C')],'B':[imp('A')],'C':[]},{'A','B','C'})
    check('diamond late meta route revisits descendants',lambda:review.check_graph(nodes,edges,'R')['meta_true']==3)
    dupnodes,dupedges=graph({'R':[imp('A'),imp('A',True)],'A':[]},{'A'})
    check('duplicate imports retain independent edge positions',lambda:review.check_graph(dupnodes,dupedges,'R')['edges']==2)
    plainnodes,plainedges=graph({'R':[imp('A')],'A':[]},set())
    check('no-meta graph least fixed point is empty',lambda:review.check_graph(plainnodes,plainedges,'R')['meta_true']==0)
    for key,value in [('index',True),('index',-1),('meta',0),('exported',1),('all',None),('name','Missing'),('from','Missing')]:
        changed=copy.deepcopy(edges);changed[0][key]=value
        check('graph edge mutation '+key+':'+repr(value),lambda changed=changed:review.check_graph(nodes,changed,'R'),True)
    changed=copy.deepcopy(edges);changed[0]['unknown']=False
    check('unknown edge field',lambda:review.check_graph(nodes,changed,'R'),True)
    changed=copy.deepcopy(edges);changed[0],changed[1]=changed[1],changed[0]
    check('per-source edge order cannot change',lambda:review.check_graph(nodes,changed,'R'),True)
    check('edge deletion',lambda:review.check_graph(nodes,edges[1:],'R'),True)
    check('extra duplicate edge',lambda:review.check_graph(nodes,edges+[edges[0]],'R'),True)
    changed=copy.deepcopy(nodes);changed['D']=dict(ordered_imports=[],needsIRTrans=False)
    check('unreachable source node',lambda:review.check_graph(changed,edges,'R'),True)
    cn,ce=graph({'R':[imp('A')],'A':[imp('R')]},set())
    check('cycle including root',lambda:review.check_graph(cn,ce,'R'),True)
    cn,ce=graph({'R':[imp('A')],'A':[imp('B')],'B':[imp('A')]},set())
    check('internal cycle',lambda:review.check_graph(cn,ce,'R'),True)
    for name in ('A','B','C'):
        changed=copy.deepcopy(nodes);changed[name]['needsIRTrans']=False
        check('lost meta reachability '+name,lambda changed=changed:review.check_graph(changed,edges,'R'),True)
    changed=copy.deepcopy(plainnodes);changed['A']['needsIRTrans']=True
    check('overapproximated meta fixed point',lambda:review.check_graph(changed,plainedges,'R'),True)
    changed=copy.deepcopy(nodes);changed['A']['needsIRTrans']=1
    check('meta numeric Bool coercion',lambda:review.check_graph(changed,edges,'R'),True)
    # Add recursive primitive-type identity to ordinary mapping equality.
    def strict_private(nodes,companions):
        review.check_private(nodes,companions,model)
        for row in companions:
            expected=model.companion_requirements(nodes[row['module']]['module_header'])
            if not same_typed(row['source_private_requirement_model'],expected):raise ValueError('typed companion model mismatch')
            for key in ('module_header_from_retained_source','compiled_ModuleData_isModule_and_imports_must_match_source','legacy_ir_sig_lookup_and_absence_must_be_observed'):
                if type(row[key]) is not bool:raise ValueError('companion primitive Bool')
        return True
    check('strict typed check of every retained actual companion row',lambda:strict_private(frontier['nodes'],frontier['companions']))
    selected=frontier['companions'][0]; name=selected['module']
    ns={review.ROOT_NAME:frontier['nodes'][review.ROOT_NAME],name:frontier['nodes'][name]}
    cs=[copy.deepcopy(selected)]
    check('tiny exact private companion record',lambda:strict_private(ns,cs))
    for key in ('full_private_source_requirement','hasData','importAll','needsIR'):
        for value in (False,0,1,None):
            changed=copy.deepcopy(ns);changed[name][key]=value
            check('private node '+key+':'+repr(value),lambda changed=changed:strict_private(changed,cs),True)
    changes=[('required_ordered_olean_parts',['olean','olean.private','olean.server']),
        ('required_ordered_olean_parts',['olean']),('required_ordered_ir_parts',['ir']),
        ('required_ordered_ir_parts',None),('actual_provider_root','/fiction'),
        ('actual_companion_bytes_or_hashes',{}),('compiled_ModuleData_isModule_and_imports_must_match_source',False),
        ('module_header_from_retained_source',1),('legacy_ir_sig_lookup_and_absence_must_be_observed',0)]
    for key,value in changes:
        changed=copy.deepcopy(cs);changed[0][key]=value
        check('companion field '+key+':'+repr(value),lambda changed=changed:strict_private(ns,changed),True)
    for key,value in [('runtime_acceptance',True),('proof_acceptance',True),('full_port_complete',True),
        ('actual_provider','fiction'),('actual_companion_bytes',0),('actual_companion_hashes',[]),
        ('E7_audit_refuses_absent_required_ir_pair',False),('loader_allows_absent_ir_sig',False),
        ('same_selected_olean_stem_for_all_companions_required',False),('runtime_acceptance',0),
        ('compiled_header_and_import_correspondence_required',1)]:
        changed=copy.deepcopy(cs);changed[0]['source_private_requirement_model'][key]=value
        check('nested companion field '+key+':'+repr(value),lambda changed=changed:strict_private(ns,changed),True)
    check('missing companion row',lambda:strict_private(ns,[]),True)
    check('duplicated companion row',lambda:strict_private(ns,cs+cs),True)
    check('legacy source needs separate IR presence evidence',lambda:model.companion_requirements(False)['ir_parts'] is None and model.companion_requirements(False)['ir_sig_presence_observation_required'] is True)
    check('missing source does not invent companion list',lambda:model.companion_requirements(None)['olean_parts'] is None)
    for value in (0,1,'module',[],{}):check('companion header type '+repr(value),lambda value=value:model.companion_requirements(value),True)
    valid=gzip_bytes(b'{"metadata":true}')
    check('bounded single gzip metadata accepted',lambda:review.decode_inventory(valid,64)==({'metadata':True},17))
    for label,raw,cap in [('truncated',valid[:-1],64),('junk trailing',valid+b'x',64),
        ('zero trailing',valid+b'\0',64),('concatenated members',valid+valid,64),('over limit',valid,3),
        ('wrong wrapper',zlib.compress(b'{}'),64),('duplicate JSON key',gzip_bytes(b'{"x":1,"x":2}'),64),
        ('nonfinite JSON',gzip_bytes(b'{"x":NaN}'),64),('invalid UTF8',gzip_bytes(b'\xff'),64)]:
        check('gzip '+label,lambda raw=raw,cap=cap:review.decode_inventory(raw,cap),True)
    check('strict duplicate metadata key',lambda:review.strict(b'{"x":1,"x":2}'),True)
    def mini_package(config=None,sources=None):
        config=config or b'name="Demo"\n[[lean_lib]]\nname="A"\n'
        sources={'A.lean':b'module\n'} if sources is None else sources
        return dict(root='SOURCE/Demo',config=config,
            inventory={'lakefile.toml':hashlib.sha256(config).hexdigest(),**{n:hashlib.sha256(raw).hexdigest() for n,raw in sources.items()}},sources=sources)
    package=mini_package()
    check('minimal pure source catalog',lambda:len(cat.Catalog('4.37.0-nightly-2026-10-20',{'demo':package},[]).modules)==1)
    changed=copy.deepcopy(package);changed['sources']={}
    check('catalog incomplete source membership',lambda:cat.Catalog('4.37.0-nightly-2026-10-20',{'demo':changed},[]),True)
    changed=copy.deepcopy(package);changed['sources']['A.lean']=b'module\n-- changed'
    check('catalog source digest mismatch',lambda:cat.Catalog('4.37.0-nightly-2026-10-20',{'demo':changed},[]),True)
    check('catalog local tool name collision',lambda:cat.Catalog('4.37.0-nightly-2026-10-20',{'demo':package},[('A',)]),True)
    config=b'name="Demo"\nplugins=["fiction"]\n[[lean_lib]]\nname="A"\n'
    check('catalog unselected plugin configuration',lambda:cat.Catalog('4.37.0-nightly-2026-10-20',{'demo':mini_package(config)},[]),True)
    check('unselected tool version',lambda:cat.Catalog('fiction',{'demo':package},[]),True)

assert not DENIED, DENIED
summary=dict(schema='native_explicit_e7_independent_adversarial_cases_v2',total=len(results),
    passed=sum(x['passed'] for x in results),failed=[x for x in results if not x['passed']],
    cases=results,strict_primitive_type_companion_supplement_on_all_2960_rows=True,
    actual_compiler_loader_kernel_or_runtime_execution=False,actual_provider_or_original_artifact_access=False,
    definition_level_correspondence_proved=False,proof_acceptance=False,execution_authorization=False,full_port_complete=False)
with (OUT/'adversarial-results-v2.json').open('x') as f:
    json.dump(summary,f,indent=2,sort_keys=True,allow_nan=False);f.write('\n')
print(json.dumps({k:summary[k] for k in ('total','passed','failed')}))
if summary['failed']:raise SystemExit(1)
