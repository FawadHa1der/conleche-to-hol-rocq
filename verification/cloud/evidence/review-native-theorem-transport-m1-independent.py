#!/usr/bin/env python3
"""Prepare independent source hash checks and pure M1 transport fixtures."""
import ast
import hashlib
import json
from pathlib import Path

R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud'
A=C/'evidence/native-explicit-theorem-transport-source-v1'
O=C/'evidence/native-explicit-theorem-transport-independent-v1';O.mkdir()
checks={}
def bind(path,digest=None,size=None):
    path=Path(path);path=path if path.is_absolute()else R/path
    assert path.is_relative_to(R)and '..'not in path.parts
    assert not str(path).endswith(('.tar','.tar.gz','.vo','.olean','.so','.a'))
    b=path.read_bytes();h=hashlib.sha256(b).hexdigest()
    if digest is not None:assert h==digest,(str(path),h,digest)
    if size is not None:assert len(b)==size
    checks[str(path)]={'sha256':h,'bytes':len(b)};return b
def save(path,value):
    with path.open('x')as f:json.dump(value,f,sort_keys=True,indent=2);f.write('\n')
candidate=json.loads(bind(C/'native-explicit-theorem-transport-source-v1.json','b6fda6b9b05a33e2ce3b9a5cb887ccd27391fa93b6212a00faf6ea53953864ef'))
freeze=json.loads(bind(A/'source-freeze.json','854fcaee93d7d4425bc95053d185f645e9e75d3e1c980f5403b9c88ce6ffdd87'))
manifest=json.loads(bind(A/'manifest.json','311c018e1bd16f79d9d7d65dfd25250a13f17c4ec312a57fedc84b3670b71941'))
for p,v in manifest['files'].items():bind(p,v['sha256'],v['bytes'])
pins=json.loads(bind(A/'input-pins.json',candidate['input_pins']['sha256']))
assert len(pins['files'])==3376
for p,v in pins['files'].items():bind(p,v['sha256'],v['bytes'])
root=C/'native-explicit-theorem-audit-root-source-review-v1.json'
root_review=json.loads(bind(root));assert checks[str(root)]['sha256'].startswith('1cfcb5d9')
assert root_review['source_review_passed']is True and root_review['original_D_unmet_and_unchanged']is True
consumer=bind(A/'transport_consumer.py',candidate['consumer']['sha256'])
tree=ast.parse(consumer)
assert all(isinstance(n,(ast.Import,ast.Assign,ast.FunctionDef))or(isinstance(n,ast.Expr)and isinstance(n.value,ast.Constant))for n in tree.body)
assert {alias.name for n in tree.body if isinstance(n,ast.Import)for alias in n.names}=={'hashlib','json','re'}
for n in ast.walk(tree):
    if isinstance(n,ast.Call)and isinstance(n.func,ast.Name):assert n.func.id not in {'open','exec','eval','compile','__import__'}
save(O/'static-checks.json',{'schema':'native_theorem_transport_M1_independent_static_v1','checked_files':checks,
    'prerequisite_input_count':3376,'consumer_has_no_IO_or_dynamic_load_calls':True,'consumer_imports':['hashlib','json','re'],
    'retained_compressed_inventory_hashed_as_repository_bytes_only':True,'actual_archive_payload_or_runtime_reads':False,
    'root_source_spec_review_sha256':checks[str(root)]['sha256'],'proof_acceptance':False,'full_port_complete':False})
harness=bind(A/'test_transport.py',candidate['fixture_suite']['sha256']).decode()
harness=harness.replace('HERE = Path(__file__).resolve().parent','HERE = Path('+repr(str(A))+')')
harness=harness.replace('RESULT = HERE / sys.argv[1]','RESULT = Path('+repr(str(O/'pure-results.json'))+')')
harness=harness.replace('if RESULT.parent != HERE or RESULT.exists():','if RESULT.parent != Path('+repr(str(O))+') or RESULT.exists():')
marker='summary = dict(schema=';assert harness.count(marker)==1
extra='''
# Independent mutations recompute producer hashes and the ACK, so semantic
# checks, not a stale envelope, must refuse them.
author_count=len(results)
def rebind_roots(rs):
    constants=[r['info']for r in rs if r.get('kind')=='constant']
    for r in rs:
        if r.get('kind')=='root':
            val=next(v[1]for v in constants if v[1]['name']==r['name'])
            r['declaredTypeSha256']=c.digest(val['type']);r['proofSha256']=c.digest(val['value'])
            r['levelParams']=val['levelParams'];r['proofCheck']=ok(val['type'])
            r['expandedGraphSha256']=c.digest(m.strict_graph(constants,[r['name']],expanded=True))
    return rs
def nth_binder(expr,depth):
    for _ in range(depth):expr=expr[3]
    return expr
with patch.object(builtins,'open',forbidden),patch.object(Path,'open',forbidden), \\
     patch.object(subprocess,'Popen',forbidden),patch.object(socket,'socket',forbidden):
    base,contract=fixture();n=len(contract['expectedConstantNames'])
    for alias_index,arity in [(2,6),(3,5)]:
        row_index=next(i for i,r in enumerate(base)if r.get('kind')=='constant'and r['info'][1]['name']==contract['roots'][alias_index])
        for depth in range(arity):
            for kind in ['domain','visibility']:
                rs=copy.deepcopy(base);node=nth_binder(rs[row_index]['info'][1]['value'],depth)
                if kind=='domain':node[2]=['sort',['succ',['zero']]]
                else:node[4]='strictImplicit'if node[4]!='strictImplicit'else'default'
                rebind_roots(rs)
                check(f'peer alias{alias_index} binder{depth} rehashed {kind}',lambda rs=rs:run(rs,contract),message='domain disagreement'if kind=='domain'else'BinderInfo disagreement')
        for params in [[],[m.name('v')],[m.name('w'),m.name('w')],[m.name('w'),m.name('unused')]]:
            rs=copy.deepcopy(base);rs[row_index]['info'][1]['levelParams']=params
            check(f'peer alias{alias_index} exact universe {params}',lambda rs=rs:run(rs,contract))
        rs=copy.deepcopy(base);tail=nth_binder(rs[row_index]['info'][1]['value'],arity)
        tail[2]=['bvar','1'];rebind_roots(rs)
        check(f'peer alias{alias_index} repeated argument rehashed',lambda rs=rs:run(rs,contract),message='alias argument changed')
    # Dependent domains use the surrounding binder context, not a fresh depth0.
    rs=copy.deepcopy(base)
    for r in rs:
        if r.get('kind')=='constant'and r['info'][1]['name']in(contract['roots'][0],contract['roots'][2]):
            for field in ['type','value']:nth_binder(r['info'][1][field],1)[2]=['bvar','0']
    rebind_roots(rs);check('peer dependent binder context positive',lambda:run(rs,contract),True)
    # The exact raw grammar survives binding names and metadata.
    for replacement in [1,False,'01','+1','-0','１']:
        raw=encode(base);acknowledgment=ack(raw,contract);acknowledgment['stdoutBytes']=replacement
        check('peer ACK noncanonical byte count '+repr(replacement),lambda a=acknowledgment:run(base,contract,acknowledgment=a))
    raw=encode(base)
    for label,changed in [('CRLF',raw.replace(b'\\n',b'\\r\\n')),('UTF8-BOM',b'\\xef\\xbb\\xbf'+raw),
        ('canonical unicode escaped',raw.replace(b'fixture-not-runtime',b'fixtur\\u0065-not-runtime',1)),
        ('surrogate-low',raw.replace(b'fixture-not-runtime',b'\\udfff',1))]:
        check('peer canonical '+label,lambda changed=changed:run(base,contract,raw=changed))
    for field in ['candidateSha256','emitterSha256','nonce','mainModule','authorities']:
        ct=copy.deepcopy(contract)
        ct[field]=m.name('Other')if field=='mainModule'else []if field=='authorities'else'f'*64
        check('peer independent header identity '+field,lambda ct=ct:run(base,ct))
    for field in ['identitySha256','sourceSha256','privateCompanionsSha256']:
        ct=copy.deepcopy(contract);ct['providers'][0][field]='invalid'
        check('peer provider identity grammar '+field,lambda ct=ct:run(base,ct))
    ct=copy.deepcopy(contract);ct['providers'].append(copy.deepcopy(ct['providers'][0]))
    check('peer duplicate provider ref',lambda:run(base,ct))
    ct=copy.deepcopy(contract);ct['expectedConstantNames'].reverse()
    check('peer independent names order',lambda:run(base,ct))
    ct=copy.deepcopy(contract);ct['expectedConstantNames'].append(ct['expectedConstantNames'][-1])
    check('peer duplicate independent name',lambda:run(base,ct))
    rs=copy.deepcopy(base);rs[-2]['gates'].reverse()
    check('peer open gates reordered',lambda:run(rs,contract))
    for replacement in ['true',1,None,False]:
        rs=copy.deepcopy(base);rs[-1]['rootCompletion'][0]=replacement
        check('peer completion bitmap strict '+repr(replacement),lambda rs=rs:run(rs,contract))
    # Origins need not be unique: module artifact roles may share an origin.
    # This demonstrates the documented external per-declaration supplier limit.
    ct=copy.deepcopy(contract);provider=copy.deepcopy(ct['providers'][0]);provider['ref']='second-role';provider['identitySha256']='a'*64;ct['providers'].append(provider)
    rs=copy.deepcopy(base);rs[1]['providerRef']='second-role'
    check('peer same-origin provider roles are consistency only',lambda:run(rs,ct),True)
    # Imported origins preserve index bytes and exact provider match.
    ct=copy.deepcopy(contract);rs=copy.deepcopy(base);origin={'tag':'imported','module':m.name('M'),'index':'0'};ct['providers'][0]['origin']=origin
    for r in rs:
        if r.get('kind')in('constant','compiledView'):r['origin']=copy.deepcopy(origin)
    check('peer imported provider index positive',lambda:run(rs,ct),True)
    rs[1]['origin']['index']='1';check('peer imported index mismatch',lambda:run(rs,ct))
    # Actual kernel/collector authentication is never conferred by M1 success.
    rs=copy.deepcopy(base);rs[1+n]['proofCheck']=ok(['sort',['zero']])
    check('peer synthetic kernel-result authentication stays external',lambda:run(rs,contract),True)
independent_count=len(results)-author_count
assert author_count==424
'''
harness=harness.replace(marker,extra+'\n'+marker)
harness=harness.replace("total=len(results), passed=", "author_cases=author_count, independent_cases=independent_count, total=len(results), passed=")
path=O/'pure-transport-review.py'
with path.open('x')as f:f.write(harness)
print(json.dumps({'checked_files':len(checks),'harness':str(path),'sha256':hashlib.sha256(path.read_bytes()).hexdigest()}))
