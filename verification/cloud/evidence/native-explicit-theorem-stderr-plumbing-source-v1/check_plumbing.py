"""Pure source checks and Python framing transcriptions; never executes Lean."""
import ast
import builtins
import copy
import hashlib
import json
from pathlib import Path
import re
import socket
import subprocess
from types import SimpleNamespace
from unittest.mock import patch

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
HERE = Path(__file__).resolve().parent
M2 = CLOUD / 'evidence/native-explicit-theorem-transport-m2-source-v1'
OLD = CLOUD / 'evidence/native-explicit-theorem-audit-source-v1'
PARTS = [OLD / 'NativeExplicitAuditV1.lean',
    CLOUD / 'evidence/native-explicit-theorem-emitter-bindings-source-v1/EmitterBindings.lean',
    CLOUD / 'evidence/native-explicit-theorem-codec-source-v1/CanonicalHash.lean',
    CLOUD / 'evidence/native-explicit-theorem-codec-source-v1/StructuralJson.lean',
    HERE / 'RawStderrPlumbing.lean']
parts = [p.read_bytes() for p in PARTS]
assembled = HERE / 'NativeExplicitAuditStderrPlumbingV1.lean'
if not assembled.exists():
    with assembled.open('xb') as f: f.write(b'\n'.join(parts))
assembled_bytes = assembled.read_bytes()
source = parts[-1].decode()
code = re.sub(r'/-.*?-/', '', source, flags=re.S)
model_ns = {}
exec(compile((OLD / 'source_spec_model.py').read_bytes(), 'frozen synthetic structural model', 'exec'), model_ns)
m = SimpleNamespace(**model_ns)
consumer_ns = {}
exec(compile((M2 / 'stderr_consumer.py').read_bytes(), 'frozen M2 consumer', 'exec'), consumer_ns)
c = SimpleNamespace(**consumer_ns)
fixture_source = (M2 / 'test_stderr_transport.py').read_bytes()
fixture_ast = ast.parse(fixture_source)
fixture_names = {'ok', 'application', 'binders', 'fixture', 'ack', 'wire', 'collection'}
selected = [n for n in fixture_ast.body if isinstance(n, ast.FunctionDef) and n.name in fixture_names]
assert {n.name for n in selected} == fixture_names
fixture_ns = dict(m=m, c=c, copy=copy, hashlib=hashlib)
exec(compile(ast.Module(body=selected, type_ignores=[]), 'selected pure M2 fixture functions only', 'exec'), fixture_ns)

results = []
def check(label, predicate):
    try:
        assert predicate()
        results.append(dict(label=label, passed=True))
    except Exception as ex:
        results.append(dict(label=label, passed=False, error=type(ex).__name__ + ': ' + str(ex)))

def refuses(operation):
    try: operation()
    except (ValueError, TypeError, RuntimeError): return True
    return False

def canonical(value):
    if value is None: return 'null'
    if type(value) is bool: return 'true' if value else 'false'
    if type(value) is str:
        value.encode('utf-8', 'strict')
        return json.dumps(value, ensure_ascii=False)
    if type(value) is list: return '[' + ','.join(canonical(x) for x in value) + ']'
    if type(value) is dict:
        if any(type(k) is not str for k in value): raise ValueError('string keys only')
        return '{' + ','.join(canonical(k) + ':' + canonical(value[k]) for k in sorted(value)) + '}'
    raise ValueError('numeric JSON forbidden')

def line(value): return (canonical(value) + '\n').encode('utf-8')

def footer(fields):
    entries = [('schema', c.SCHEMA), ('kind', 'footer')] + fields
    keys = [key for key, _ in entries]
    if len(keys) != len(set(keys)): raise ValueError('duplicate or reserved footer field')
    return dict(entries)

def header(bindings, effective, supplied):
    if type(effective) is not bool: raise TypeError('Lean Bool transcription input')
    if effective: raise ValueError('Raw stderr requires false')
    return dict(schema=c.SCHEMA, kind='header',
        candidateSha256=bindings['candidateSha256'], emitterSha256=bindings['emitterSha256'],
        runContractSha256=bindings['runContractSha256'], nonce=bindings['nonce'],
        roots=supplied['roots'], authorities=[
            dict(id='source-authority-manifest', kind='source-manifest', sha256=bindings['sourceAuthoritySha256']),
            dict(id='tool-provider-authority-manifest', kind='tool-provider-manifest', sha256=bindings['toolAuthoritySha256'])],
        mainModule=supplied['mainModule'], universePolicy='ordered-alpha-only',
        checkedConstantCount=str(supplied['checkedConstantCount']), checkedCSimpCount=str(supplied['checkedCSimpCount']),
        auditChannel='stderr', stderrAsMessages=effective)

def prepare(bindings, effective, supplied):
    h = header(bindings, effective, supplied)
    f = footer(supplied['footerFields'])
    return [line(h)] + [line(r) for r in supplied['middleRecords']] + [line(f)]

def synthetic():
    rows, contract = fixture_ns['fixture']()
    bindings = {k: contract[k] for k in ('candidateSha256', 'emitterSha256', 'runContractSha256', 'nonce', 'compiledObligationsSha256')}
    bindings.update(sourceAuthoritySha256='a'*64, toolAuthoritySha256='b'*64)
    supplied = dict(mainModule=rows[0]['mainModule'], roots=rows[0]['roots'],
        checkedConstantCount=int(rows[0]['checkedConstantCount']), checkedCSimpCount=0,
        middleRecords=rows[1:-1], footerFields=[(k, v) for k, v in rows[-1].items() if k not in ('schema', 'kind')])
    contract['authorities'] = header(bindings, False, supplied)['authorities']
    return bindings, supplied, contract

def m2_check(bindings, supplied, contract):
    raw = b''.join(prepare(bindings, False, supplied))
    ack = fixture_ns['ack'](raw, contract)
    ack_raw = fixture_ns['wire'](ack)
    collection_raw = fixture_ns['wire'](fixture_ns['collection'](b'', raw, ack, ack_raw))
    return c.validate_stream(b'', raw, ack_raw, collection_raw, contract, m)

def model_emit(effective, bindings, build, events, fail_write=None, fail_flush=False):
    events.append('read-option')
    if effective: raise ValueError('option true')
    events.append('read-seven-bindings')
    events.append('pure-supplier')
    supplied = build(bindings)
    events.append('prepare-all-lines')
    lines = prepare(bindings, effective, supplied)
    events.append('get-current-stderr')
    written = []
    for i, raw in enumerate(lines):
        events.append('write-' + str(i))
        if i == fail_write: raise RuntimeError('simulated write failure')
        written.append(raw)
    events.append('flush-after-footer')
    if fail_flush: raise RuntimeError('simulated flush failure')
    return written

def forbidden(*args, **kwargs): raise RuntimeError('actual side effect forbidden in pure fixtures')

with patch.object(builtins, 'open', forbidden), patch.object(Path, 'open', forbidden), \
     patch.object(subprocess, 'Popen', forbidden), patch.object(socket, 'socket', forbidden):
    check('assembly is byte concatenation of four frozen parts and new fragment', lambda: assembled_bytes == b'\n'.join(parts))
    imports = re.findall(rb'^import .+$', assembled_bytes, re.M)
    check('exact eleven original imports', lambda: len(imports) == 11 and imports == re.findall(rb'^import .+$', parts[0], re.M))
    env_names = re.findall(rb'"(CONLECHE_AUDIT_[A-Z0-9_]+)"', assembled_bytes)
    check('exact seven original binding names', lambda: len(env_names) == 7 and len(set(env_names)) == 7 and env_names == re.findall(rb'"(CONLECHE_AUDIT_[A-Z0-9_]+)"', parts[1]))
    check('no semantic completion flag constructor', lambda: 'sourceAuditComplete' not in code)
    check('no invocation', lambda: not re.search(r'(?m)^\s*(run_cmd|#eval|#check|#print|initialize|builtin_initialize)\b', code))
    check('supplier has pure Except signature', lambda: '(build : EmitterBindings.Values → Except String SuppliedSemanticRecords)' in code)
    check('source uses reviewed canonical and structural modules', lambda: 'Codec.canonical record' in code and 'supplied.roots.map StructuralJson.name' in code and 'StructuralJson.name supplied.mainModule' in code)
    check('effective option guard precedes bindings and writing', lambda: code.index('let effectiveStderrAsMessages := Lean.Core.stderrAsMessages.get (← getOptions)') < code.index('if effectiveStderrAsMessages then\n    throwError') < code.index('let bindings ← EmitterBindings.readValues') < code.index('  writePreparedLines lines'))
    check('direct current stderr, byte writes, trailing flush', lambda: 'let stream ← IO.getStderr\n  for line in lines do\n    stream.write line\n  stream.flush' in code)
    check('exact LF UTF8 construction', lambda: '((← Codec.canonical record) ++ "\\n").toUTF8' in code)
    check('no option mutation or stream replacement', lambda: not any(x in code for x in ('set_option', '.setStderr', '.withStderr', '.setStdout', '.withStdout', '.withOptions', '.setOptions', '.setIfNotSet')))
    check('no file process stdout kernel environment observation or unsafe providers', lambda: not any(x in code for x in ('IO.FS.Handle', 'IO.Process', 'IO.getStdout', 'IO.println', 'IO.eprintln', 'IO.getEnv', 'getEnv)', 'Kernel.', 'collectAxioms', 'sorry', 'axiom ', 'unsafe ')))
    check('no run-contract self-hash implementation', lambda: 'Codec.sha256' not in code and 'Codec.canonicalSha256' not in code)
    b, s, contract = synthetic()
    check('new framing passes M2 synthetic consistency', lambda: m2_check(b, s, contract)['actual_audit_accepted'] is False)
    result = m2_check(b, s, contract)
    check('fabricated consistent data do not authenticate collection', lambda: result['actual_collection_authenticated'] is False and result['effective_outer_wrapper_condition_authenticated'] is False and result['full_port_complete'] is False)
    framed = prepare(b, False, s)
    check('each record has exactly one literal LF', lambda: all(r.endswith(b'\n') and r.count(b'\n') == 1 for r in framed))
    check('header is first and footer is last', lambda: json.loads(framed[0])['kind'] == 'header' and json.loads(framed[-1])['kind'] == 'footer')
    check('middle record bytes exactly preserved canonically', lambda: framed[1:-1] == [c.canonical(r) + b'\n' for r in s['middleRecords']])
    check('supplied module and roots structurally unchanged', lambda: json.loads(framed[0])['mainModule'] == s['mainModule'] and json.loads(framed[0])['roots'] == s['roots'])
    check('counts encoded as canonical decimal strings', lambda: json.loads(framed[0])['checkedConstantCount'] == str(s['checkedConstantCount']) and json.loads(framed[0])['checkedCSimpCount'] == '0')
    for i in range(128):
        value = {'ascii': chr(i), 'nested': [chr(i), False, None]}
        check('canonical ASCII ' + str(i), lambda value=value: line(value) == c.canonical(value) + b'\n')
    for cp in (0x80, 0x7ff, 0x800, 0xd7ff, 0xe000, 0xffff, 0x10000, 0x10ffff):
        value = {chr(cp): [chr(cp)]}
        check('canonical Unicode ' + hex(cp), lambda value=value: line(value) == c.canonical(value) + b'\n')
    for value in (0, 1, -1, 1.0, float('inf'), float('nan'), {'v': 0}, ['x', 1]):
        check('numeric value refused ' + repr(value), lambda value=value: refuses(lambda: line(value)))
    for key in ('schema', 'kind', 'counts', 'sourceAuditComplete', 'errors'):
        fields = [(key, 'a'), (key, 'b')] if key not in ('schema', 'kind') else [(key, 'a')]
        check('duplicate footer key ' + key, lambda fields=fields: refuses(lambda: footer(fields)))
    mutations = {
        'no middle records': lambda x: x.update(middleRecords=[]),
        'missing first constant': lambda x: x['middleRecords'].pop(0),
        'missing footer semantic fields': lambda x: x.update(footerFields=[]),
        'false completion supplied': lambda x: x.update(footerFields=[(k, False if k == 'sourceAuditComplete' else v) for k, v in x['footerFields']]),
        'empty roots supplied': lambda x: x.update(roots=[]),
        'wrong constant count supplied': lambda x: x.update(checkedConstantCount=x['checkedConstantCount'] + 1),
        'diagnostic wrapper substituted': lambda x: x.update(middleRecords=[{'severity': 'information', 'data': 'fiction'}]),
        'wrong main module supplied': lambda x: x.update(mainModule=m.name('Different')),
        'compiledView absent': lambda x: x.update(middleRecords=[r for r in x['middleRecords'] if r['kind'] != 'compiledView']),
        'compiled obligations absent': lambda x: x.update(middleRecords=[r for r in x['middleRecords'] if r['kind'] != 'compiledObligations']),
        'root judgment absent': lambda x: x.update(middleRecords=[r for r in x['middleRecords'] if r['kind'] != 'root'])}
    for label, mutate in mutations.items():
        changed = copy.deepcopy(s); mutate(changed)
        check('plumbing does not manufacture semantics: ' + label, lambda changed=changed: bool(prepare(b, False, changed)) and refuses(lambda: m2_check(b, changed, contract)))
    events = []
    check('true option aborts before bindings/supplier/stream', lambda: refuses(lambda: model_emit(True, b, lambda _: s, events)) and events == ['read-option'])
    events = []; output = model_emit(False, b, lambda _: s, events)
    check('modeled successful sink preserves every byte and flush order', lambda: output == framed and events[-1] == 'flush-after-footer' and events.index('prepare-all-lines') < events.index('get-current-stderr'))
    changed = copy.deepcopy(s); changed['middleRecords'].append({'bad': 7})
    events = []
    check('numeric failure before getStderr or writes', lambda: refuses(lambda: model_emit(False, b, lambda _: changed, events)) and events == ['read-option', 'read-seven-bindings', 'pure-supplier', 'prepare-all-lines'])
    for position in (0, 1, len(framed)-1):
        events = []
        check('simulated write failure never flushes ' + str(position), lambda position=position, events=events: refuses(lambda: model_emit(False, b, lambda _: s, events, fail_write=position)) and 'flush-after-footer' not in events)
    events = []
    check('simulated flush failure propagates', lambda: refuses(lambda: model_emit(False, b, lambda _: s, events, fail_flush=True)) and events[-1] == 'flush-after-footer')

summary = dict(schema='native_stderr_plumbing_pure_source_cases_v1', total=len(results),
    passed=sum(row['passed'] for row in results), failed=[row for row in results if not row['passed']],
    cases=results, selected_fixture_functions=sorted(fixture_names),
    selected_fixture_source_sha256=hashlib.sha256(fixture_source).hexdigest(),
    fixture_extraction='Only the seven named top-level function ASTs; no original test module top-level execution.',
    actual_Lean_execution=False, semantic_supplier_implemented=False, actual_process_collection=False,
    execution_authorization=False, proof_acceptance=False, full_port_complete=False)
with (HERE / 'pure-source-results-v1.json').open('x') as f:
    json.dump(summary, f, indent=2, sort_keys=True, allow_nan=False); f.write('\n')
print(json.dumps({k: summary[k] for k in ('total', 'passed', 'failed')}))
if summary['failed']: raise SystemExit(1)
