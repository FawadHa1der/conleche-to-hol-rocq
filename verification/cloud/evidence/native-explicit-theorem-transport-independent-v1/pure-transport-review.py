"""Synthetic transport fixtures only; positive rows are NOT Lean proofs."""
import builtins
import copy
import hashlib
import json
from pathlib import Path
import socket
import subprocess
import sys
from types import SimpleNamespace
from unittest.mock import patch

HERE = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/native-explicit-theorem-transport-source-v1')
OLD = HERE.parent / 'native-explicit-theorem-audit-source-v1'
model_ns = {}
exec(compile((OLD / 'source_spec_model.py').read_bytes(), 'pinned structural fixture model', 'exec'), model_ns)
m = SimpleNamespace(**model_ns)
consumer_ns = {}
exec(compile((HERE / 'transport_consumer.py').read_bytes(), 'transport consumer candidate', 'exec'), consumer_ns)
c = SimpleNamespace(**consumer_ns)
RESULT = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/native-explicit-theorem-transport-independent-v1/pure-results.json')
if RESULT.parent != Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/native-explicit-theorem-transport-independent-v1') or RESULT.exists():
    raise ValueError('new result basename required')


def ok(x): return {'tag': 'ok', 'value': x}
def application(head, args):
    for arg in args: head = ['app', head, arg]
    return head
def binders(tag, arity, body):
    for i in reversed(range(arity)):
        body = [tag, m.name('binder' + str(i)), ['sort', ['zero']], body,
                'instImplicit' if i == 1 else 'default']
    return body


def fixture(extra=None):
    roots = c.expected_roots(m)
    constants = [['axiomInfo', {'name': n, 'levelParams': [], 'type': ['sort', ['zero']], 'isUnsafe': False}]
                 for n in m.EXPECTED_AXIOMS]
    proof = application(['const', m.EXPECTED_AXIOMS[0], []],
                        [['const', n, []] for n in m.EXPECTED_AXIOMS[1:]])
    for i, n in enumerate(roots):
        arity = 6 if i % 2 == 0 else 5
        body = proof if i < 2 else application(['const', roots[i % 2], [['param', m.name('w')]]],
                                               [['bvar', str(k)] for k in reversed(range(arity))])
        constants.append(['thmInfo', {'name': n, 'levelParams': [m.name('w')],
            'type': binders('forallE', arity, ['sort', ['zero']]),
            'value': binders('lam', arity, body), 'all': [n]}])
    if extra is not None: constants.append(extra)
    constants.sort(key=lambda x: m.key(x[1]['name']))
    by_name = {m.key(v[1]['name']): v for v in constants}
    origin = {'tag': 'local', 'module': m.name('NativeExplicitAuditV1')}
    contract = dict(schema='native_explicit_theorem_run_contract_v1', candidateSha256='1'*64,
        emitterSha256='2'*64, runContractSha256='3'*64, nonce='4'*64, roots=roots,
        authorities=[{'id': 'synthetic', 'kind': 'fixture-not-runtime', 'sha256': '5'*64}],
        mainModule=m.name('NativeExplicitAuditV1'), universePolicy='ordered-alpha-only',
        expectedConstantNames=[v[1]['name'] for v in constants], expectedCSimpEntries=[],
        providers=[dict(ref='fixture', origin=origin, identitySha256='6'*64,
                        sourceSha256='7'*64, privateCompanionsSha256='8'*64)],
        compiledObligationsSha256='9'*64, expectedStderrSha256=hashlib.sha256(b'').hexdigest(),
        expectedStderrBytes='0')
    header = {k: contract[k] for k in ('candidateSha256', 'emitterSha256', 'runContractSha256',
        'nonce', 'roots', 'authorities', 'mainModule', 'universePolicy')}
    header.update(schema=c.SCHEMA, kind='header', checkedConstantCount=str(len(constants)), checkedCSimpCount='0')
    rows = [header] + [dict(kind='constant', index=str(i), info=v, origin=copy.deepcopy(origin),
                          providerRef='fixture') for i, v in enumerate(constants)]
    for i, n in enumerate(roots):
        val = by_name[m.key(n)][1]
        rows.append(dict(kind='root', name=n, original=roots[i % 2],
            declaredTypeSha256=c.digest(val['type']), proofSha256=c.digest(val['value']),
            levelParams=val['levelParams'], rawEquality=ok(True), alphaEquality=ok(True),
            proofCheck=ok(val['type']), proofDefEq=ok(True), typeCheck=ok(['sort', ['succ', ['zero']]]),
            pairDefEq=ok(True), aliasApplication=ok(True) if i >= 2 else None,
            stockAxioms=m.EXPECTED_AXIOMS, uncachedAxioms=m.EXPECTED_AXIOMS,
            expandedGraphSha256=c.digest(m.strict_graph(constants, [n], expanded=True)), errors=[]))
    for v in constants:
        s = c.safety(v)
        rows.append(dict(kind='compiledView', name=v[1]['name'], safety=s,
            isUnsafe=s == 'unsafe', isPartial=s == 'partial', externPresent=False, externEntries=[],
            implementedBy=['none'], computedField=False, csimp=[], regularInit=['none'],
            builtinInit=['none'], isIOUnitRegular=False, isIOUnitBuiltin=False, origin=copy.deepcopy(origin)))
    rows.append(dict(kind='compiledObligations', manifestSha256=contract['compiledObligationsSha256'],
                     gates=[dict(id=k, status='open', detail='Synthetic unresolved obligation') for k in c.GATES]))
    rows.append(dict(schema=c.SCHEMA, kind='footer', counts=dict(header='1', constant=str(len(constants)),
        root='4', compiledView=str(len(constants)), compiledObligations='1'),
        rootCompletion=[True]*4, errors=[], openGates=c.GATES, sourceAuditComplete=True))
    return rows, contract


def encode(rows): return b''.join(c.canonical(row) + b'\n' for row in rows)
def ack(raw, contract):
    return dict(schema='native_explicit_theorem_collector_ack_v1', nonce=contract['nonce'],
        runContractSha256=contract['runContractSha256'], stdoutSha256=hashlib.sha256(raw).hexdigest(),
        stdoutBytes=str(len(raw)), records=str(raw.count(b'\n')), stderrSha256=contract['expectedStderrSha256'],
        stderrBytes=contract['expectedStderrBytes'], producerExit='0', collected=True, complete=True)


results = []
def check(label, operation, accepts=False, message=None):
    try:
        value = operation()
        passed = accepts
        detail = 'accepted synthetic consistency' if accepts else 'unexpected acceptance'
        if accepts:
            assert value['actual_audit_accepted'] is False and value['proof_acceptance'] is False
            assert value['compiled_trust_accepted'] is False and value['full_port_complete'] is False
    except (ValueError, UnicodeError) as exc:
        passed = not accepts and (message is None or message in str(exc))
        detail = str(exc)
    except Exception as exc:
        passed = False
        detail = type(exc).__name__ + ': ' + str(exc)
    results.append(dict(case=label, passed=passed, detail=detail))


def run(rows, contract, raw=None, acknowledgment=None):
    if raw is None: raw = encode(rows)
    if acknowledgment is None: acknowledgment = ack(raw, contract)
    return c.validate_stream(raw, acknowledgment, contract, m)


def forbidden(*args, **kwargs): raise RuntimeError('side effect during pure fixture')


with patch.object(builtins, 'open', forbidden), patch.object(subprocess, 'Popen', forbidden), \
        patch.object(socket, 'socket', forbidden):
    base, contract = fixture()
    n = len(contract['expectedConstantNames'])
    check('complete synthetic report is consistency only', lambda: run(base, contract), True)
    # Every field of every transport row is mandatory; unknown fields also fail.
    for i, row in enumerate(base):
        for key in row:
            changed = copy.deepcopy(base); del changed[i][key]
            check(f'row {i} missing {key}', lambda x=changed: run(x, contract))
        changed = copy.deepcopy(base); changed[i]['unexpected'] = None
        check(f'row {i} unknown field', lambda x=changed: run(x, contract))
    for key in contract:
        changed = copy.deepcopy(contract); del changed[key]
        check('contract missing ' + key,
              lambda x=changed, y=ack(encode(base), contract): run(base, x, acknowledgment=y))
    a = ack(encode(base), contract)
    for key in a:
        changed = copy.deepcopy(a); del changed[key]
        check('ACK missing ' + key, lambda x=changed: run(base, contract, acknowledgment=x))
    for key, value in [('stdoutSha256', 'a'*64), ('stdoutBytes', '0'), ('records', '0'),
                       ('stderrBytes', '1'), ('stderrSha256', 'b'*64), ('nonce', 'c'*64),
                       ('runContractSha256', 'd'*64), ('producerExit', '1'),
                       ('collected', False), ('complete', False)]:
        changed = copy.deepcopy(a); changed[key] = value
        check('ACK mismatch ' + key, lambda x=changed: run(base, contract, acknowledgment=x))
    raw = encode(base)
    for label, malformed in [('missing LF', raw[:-1]), ('BOM', b'\xef\xbb\xbf' + raw),
                            ('prefix log', b'hello\n' + raw), ('suffix log', raw + b'hello\n'),
                            ('blank record', raw + b'\n'), ('trailing footer', raw + c.canonical(base[-1]) + b'\n'),
                            ('early prefix', b''.join(raw.splitlines(keepends=True)[:4])),
                            ('invalid UTF8', raw.replace(b'fixture', b'\xff', 1)),
                            ('whitespace', b' ' + raw),
                            ('duplicate key', raw.replace(b'"kind":"header"', b'"kind":"header","kind":"header"', 1)),
                            ('unpaired surrogate', raw.replace(b'fixture-not-runtime', b'\\ud800', 1))]:
        check(label, lambda x=malformed: run(base, contract, raw=x))
    for token in [b'1e999', b'-1e999', b'NaN', b'Infinity', b'-Infinity', b'0', b'1.0', b'-0']:
        for i in [0, 1, 1+n, 5+n, len(base)-2, len(base)-1]:
            fragments = raw.splitlines()
            fragments[i] = fragments[i][:-1] + b',"overflow":' + token + b'}'
            changed = b'\n'.join(fragments) + b'\n'
            check(f'numeric token {token!r} row {i}', lambda x=changed: run(base, contract, raw=x))
    for i in range(len(base)):
        changed = copy.deepcopy(base); del changed[i]
        check(f'row {i} omission with fresh ACK', lambda x=changed: run(x, contract))
    changed = copy.deepcopy(base); changed[1], changed[2] = changed[2], changed[1]
    check('constant reorder', lambda: run(changed, contract))
    changed = copy.deepcopy(base); changed[1+n], changed[2+n] = changed[2+n], changed[1+n]
    check('root reorder', lambda: run(changed, contract))
    for field in ['rawEquality', 'alphaEquality', 'proofDefEq', 'pairDefEq']:
        changed = copy.deepcopy(base); changed[1+n][field] = ok(False)
        check('false ' + field, lambda x=changed: run(x, contract))
    for field in ['proofCheck', 'typeCheck', 'pairDefEq', 'aliasApplication']:
        changed = copy.deepcopy(base); changed[3+n][field] = dict(tag='error', error='synthetic failure')
        check('error ' + field, lambda x=changed: run(x, contract))
    for value in [[], [m.EXPECTED_AXIOMS[0]], m.EXPECTED_AXIOMS + [m.name('sorryAx')],
                  m.EXPECTED_AXIOMS + [m.EXPECTED_AXIOMS[0]]]:
        changed = copy.deepcopy(base); changed[1+n]['stockAxioms'] = value
        check('bad stock axioms ' + str(len(value)), lambda x=changed: run(x, contract))
    alias_i = next(i for i, row in enumerate(base) if row.get('kind') == 'constant'
                   and row['info'][1]['name'] == contract['roots'][2])
    for label, transform, message in [
        ('lambda domain', lambda val: val['value'][2].__setitem__(1, ['succ', ['zero']]), 'domain disagreement'),
        ('lambda visibility', lambda val: val['value'].__setitem__(4, 'implicit'), 'BinderInfo disagreement'),
        ('unused universe', lambda val: val['levelParams'].append(m.name('v')), 'universe'),
    ]:
        changed = copy.deepcopy(base); val = changed[alias_i]['info'][1]; transform(val)
        # Rebind all producer hashes and graph fields: rejection must be semantic.
        constants = [r['info'] for r in changed if r.get('kind') == 'constant']
        for r in changed:
            if r.get('kind') == 'root':
                v = next(v[1] for v in constants if v[1]['name'] == r['name'])
                r['declaredTypeSha256'] = c.digest(v['type']); r['proofSha256'] = c.digest(v['value'])
                r['levelParams'] = v['levelParams']
                r['expandedGraphSha256'] = c.digest(m.strict_graph(constants, [r['name']], expanded=True))
        check(label + ' rehashed', lambda x=changed: run(x, contract), message=message)
    # Exact universe cardinality check independently closes alpha_type's omission.
    val = copy.deepcopy(base[alias_i]['info'][1]); val['levelParams'].append(m.name('unused'))
    check('unused universe direct combined alias', lambda: c.alias_check(m, val, contract['roots'][0], 6), message='ordered universe')
    for field, value in [('sourceAuditComplete', False), ('errors', ['failure']),
                         ('rootCompletion', [True]*3), ('openGates', [])]:
        changed = copy.deepcopy(base); changed[-1][field] = value
        check('footer ' + field, lambda x=changed: run(x, contract))
    for status in ['closed', 'unknown', 'ok']:
        changed = copy.deepcopy(base); changed[-2]['gates'][0]['status'] = status
        check('gate not explicitly open ' + status, lambda x=changed: run(x, contract))
    changed = copy.deepcopy(base); changed[5+n]['regularInit'] = ['some', ['anonymous']]
    check('anonymous regular init not inferred as none', lambda: run(changed, contract))
    changed[5+n]['isIOUnitRegular'] = True
    check('anonymous regular initializer retained positive', lambda: run(changed, contract), True)
    changed = copy.deepcopy(base); changed[5+n]['builtinInit'] = ['some', ['anonymous']]
    changed[5+n]['isIOUnitBuiltin'] = True
    check('anonymous builtin initializer retained positive', lambda: run(changed, contract), True)
    for field in ['implementedBy', 'regularInit', 'builtinInit']:
        changed = copy.deepcopy(base); changed[5+n][field] = ['some', m.name('missing')]
        check('missing compiled target ' + field, lambda x=changed: run(x, contract))
    changed = copy.deepcopy(base)
    changed[-2]['gates'][0]['detail'] = 'Valid non-ASCII λ 🐈 and escaped \n detail'
    check('canonical Unicode scalar positive', lambda: run(changed, contract), True)
    changed = copy.deepcopy(base)
    val = changed[alias_i]['info'][1]
    val['type'][1] = m.name('independentDeclaredDisplay')
    val['value'][1] = m.name('independentProofDisplay')
    root = changed[3+n]
    root['declaredTypeSha256'] = c.digest(val['type'])
    root['proofSha256'] = c.digest(val['value'])
    root['proofCheck'] = ok(val['type']); root['rawEquality'] = ok(False)
    check('raw false alpha true display-only boundary', lambda: run(changed, contract), True)
    # Independently known universe count and raw body reference errors are not
    # repairable by recalculating the envelope ACK.
    changed = copy.deepcopy(base); changed[alias_i]['info'][1]['value'][2] = ['fvar', m.name('free')]
    check('free lambda domain', lambda: run(changed, contract))
    changed = copy.deepcopy(base); changed[alias_i]['info'][1]['value'][2] = ['sort', ['mvar', m.name('u')]]
    check('unresolved universe', lambda: run(changed, contract))
    changed = copy.deepcopy(base); changed[alias_i]['info'][1]['value'][2] = ['const', m.name('missing'), []]
    check('missing raw reference', lambda: run(changed, contract))
    changed = copy.deepcopy(base); changed[alias_i]['info'][1]['value'][2] = ['const', m.EXPECTED_AXIOMS[0], [['zero']]]
    check('constant universe application arity', lambda: run(changed, contract))
    for field in ['isUnsafe', 'isPartial', 'computedField', 'isIOUnitRegular', 'isIOUnitBuiltin']:
        changed = copy.deepcopy(base); changed[5+n][field] = 'false'
        check('string Boolean ' + field, lambda x=changed: run(x, contract))
    changed = copy.deepcopy(base); changed[1]['providerRef'] = 'unknown'
    check('missing provider binding', lambda: run(changed, contract))
    changed = copy.deepcopy(base); changed[1]['origin'] = dict(tag='imported', module=m.name('M'), index='0')
    check('provider origin mismatch', lambda: run(changed, contract))
    changed = copy.deepcopy(base); changed[1]['info'] = ['axiomInfo', dict(name=contract['expectedConstantNames'][0],
        levelParams=[], type=['sort', ['zero']], isUnsafe=True)]
    check('unsafe logical axiom', lambda: run(changed, contract))
    changed = copy.deepcopy(base); changed[1+n]['uncachedAxioms'] = []
    check('producer independent graph claim cannot be empty', lambda: run(changed, contract))
    changed = copy.deepcopy(base); changed[1+n]['expandedGraphSha256'] = '0'*64
    check('expanded graph claim mismatch', lambda: run(changed, contract))
    changed = copy.deepcopy(base); changed[5+n]['csimp'] = [dict(fromDeclName=changed[5+n]['name'],
        toDeclName=contract['roots'][0], thmName=m.name('missing'))]
    check('missing csimp theorem', lambda: run(changed, contract))
    changed = copy.deepcopy(base); changed[5+n]['externPresent'] = True
    check('extern some empty distinct from none', lambda: run(changed, contract), True)
    changed[5+n]['externEntries'] = [['adhoc', m.name('all')], ['opaque']]
    check('ordered extern entries retained', lambda: run(changed, contract), True)
    changed[5+n]['externPresent'] = False
    check('absent extern cannot hide entries', lambda: run(changed, contract))
    changed = copy.deepcopy(base); ct = copy.deepcopy(contract)
    triple = dict(fromDeclName=changed[5+n]['name'], toDeclName=contract['roots'][0], thmName=contract['roots'][1])
    ct['expectedCSimpEntries'] = [triple]; changed[0]['checkedCSimpCount'] = '1'
    check('omitted final csimp entry fails external map binding', lambda: run(changed, ct))
    changed[5+n]['csimp'] = [triple]
    check('final csimp map is not historical phase acceptance', lambda: run(changed, ct), True)
    # Partial/unsafe entries outside the logical graph remain visible and open.
    for s in ['safe', 'unsafe', 'partial']:
        extra = ['defnInfo', dict(name=m.name('unused'), levelParams=[], type=['sort', ['zero']],
            value=['sort', ['zero']], hints=['opaque'], safety=s, all=[m.name('unused')])]
        rs, ct = fixture(extra)
        check('nonlogical ' + s + ' inventoried', lambda x=rs, y=ct: run(x, y), True)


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
with patch.object(builtins,'open',forbidden),patch.object(Path,'open',forbidden), \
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
    for label,changed in [('CRLF',raw.replace(b'\n',b'\r\n')),('UTF8-BOM',b'\xef\xbb\xbf'+raw),
        ('canonical unicode escaped',raw.replace(b'fixture-not-runtime',b'fixtur\u0065-not-runtime',1)),
        ('surrogate-low',raw.replace(b'fixture-not-runtime',b'\udfff',1))]:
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

summary = dict(schema='native_theorem_transport_synthetic_cases_v1', cases=results,
               author_cases=author_count, independent_cases=independent_count, total=len(results), passed=sum(x['passed'] for x in results),
               failed=[x for x in results if not x['passed']],
               actual_Lean_execution=False, actual_audit_accepted=False,
               positive_fixtures_are_not_Lean_proofs=True, full_port_complete=False)
with RESULT.open('x') as f:
    json.dump(summary, f, sort_keys=True, indent=2); f.write('\n')
print(json.dumps({k: summary[k] for k in ['total', 'passed', 'failed']}, indent=2))
if summary['failed']: raise SystemExit(1)
