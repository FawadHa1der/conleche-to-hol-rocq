"""Source coverage + independent known-answer checks on a Python transcription.

No Lean is executed. These fixtures do not establish Lean compilation or runtime
correspondence; later actual tests must run the exact reviewed helper too.
"""
import hashlib
import json
from pathlib import Path
import re
from types import SimpleNamespace

HERE = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/native-explicit-theorem-codec-source-v1')
ROOT = HERE.parents[3]
OLD = HERE.parent / 'native-explicit-theorem-audit-source-v1'
lean = (HERE / 'CanonicalHash.lean').read_text()
serializer = (HERE / 'StructuralJson.lean').read_text()
ns = {}
exec(compile((OLD / 'source_spec_model.py').read_bytes(), 'retained pure structural model', 'exec'), ns)
m = SimpleNamespace(**ns)


def hex_array(name):
    text = lean.split('private def ' + name + ' : Array UInt32 := #[', 1)[1].split(']', 1)[0]
    return [int(x, 16) for x in re.findall(r'0x([0-9a-f]{8})', text)]


INITIAL = hex_array('initialHash')
K = hex_array('roundConstants')
assert len(INITIAL) == 8 and len(K) == 64
MASK = 2**32 - 1


def rotr(x, n): return ((x >> n) | (x << (32-n))) & MASK


def sha_model(data):
    if len(data) >= 2**61: raise ValueError('64-bit input bit length')
    padded = data + b'\x80'
    padded += bytes((56 + 64 - ((len(data) + 1) % 64)) % 64)
    padded += (8 * len(data)).to_bytes(8, 'big')
    assert len(padded) % 64 == 0
    state = list(INITIAL)
    for offset in range(0, len(padded), 64):
        block = padded[offset:offset+64]
        words = [int.from_bytes(block[i:i+4], 'big') for i in range(0, 64, 4)]
        for i in range(16, 64):
            x, y = words[i-15], words[i-2]
            s0 = rotr(x, 7) ^ rotr(x, 18) ^ (x >> 3)
            s1 = rotr(y, 17) ^ rotr(y, 19) ^ (y >> 10)
            words.append((words[i-16] + s0 + words[i-7] + s1) & MASK)
        a,b,c,d,e,f,g,h = state
        for i in range(64):
            big1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25)
            choice = (e & f) ^ ((~e) & g)
            t1 = (h + big1 + choice + K[i] + words[i]) & MASK
            big0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22)
            majority = (a & b) ^ (a & c) ^ (b & c)
            t2 = (big0 + majority) & MASK
            a,b,c,d,e,f,g,h = (t1+t2)&MASK,a,b,c,(d+t1)&MASK,e,f,g
        state = [(x+y)&MASK for x,y in zip(state, [a,b,c,d,e,f,g,h])]
    return ''.join(f'{x:08x}' for x in state)


def quote_model(s):
    s.encode('utf-8', errors='strict')
    out = '"'
    escapes = {34: '\\"', 92: '\\\\', 8: '\\b', 9: '\\t', 10: '\\n', 12: '\\f', 13: '\\r'}
    for ch in s:
        n = ord(ch)
        out += escapes[n] if n in escapes else ('\\u00' + f'{n:02x}' if n < 32 else ch)
    return out + '"'


def canonical_model(v):
    if v is None: return 'null'
    if type(v) is bool: return 'true' if v else 'false'
    if type(v) is str: return quote_model(v)
    if type(v) is list: return '[' + ','.join(canonical_model(x) for x in v) + ']'
    if type(v) is dict:
        if any(type(k) is not str for k in v): raise ValueError('key')
        return '{' + ','.join(quote_model(k) + ':' + canonical_model(v[k]) for k in sorted(v)) + '}'
    raise ValueError('numeric JSON forbidden')


def source_function(name):
    begin = re.search(r'(?m)^(?:private )?(?:partial )?def ' + re.escape(name) + r'\b', serializer)
    assert begin, name
    tail = serializer[begin.end():]
    end = re.search(r'(?m)^(?:private )?(?:partial )?def |^end ', tail)
    return tail[:end.start()] if end else tail


coverage = {}
for function, kind in [('name','Name'), ('level','Level'), ('binderInfo','BinderInfo'),
                       ('literal','Literal'), ('sourceInfo','SourceInfo'), ('preresolved','Preresolved'),
                       ('syntaxJson','Syntax'), ('dataValue','DataValue'), ('expr','Expr'),
                       ('reducibility','ReducibilityHints'), ('definitionSafety','DefinitionSafety'),
                       ('quotKind','QuotKind'), ('constantInfo','ConstantInfo'), ('externEntry','ExternEntry')]:
    cases = re.findall(r'(?m)^  \| \.(\w+)', source_function(function))
    expected = list(m.GRAMMAR[kind])
    assert len(cases) == len(expected) and set(cases) == set(expected), (function,cases,expected)
    coverage[function] = {'kind':kind, 'cases':cases}
parts = re.split(r'(?m)^  \| \.(\w+) value =>', source_function('constantInfo'))
constant_fields = {}
for i in range(1, len(parts), 2):
    ctor, text = parts[i:i+2]
    record_kind = m.GRAMMAR['ConstantInfo'][ctor][0]
    keys = re.findall(r'\("(\w+)",', text)
    assert len(keys) == len(set(keys)), ctor
    all_keys = set(keys) | {'name','levelParams','type'}
    assert all_keys == set(m.GRAMMAR[record_kind]), (ctor,all_keys)
    assert 'common value.toConstantVal' in text
    constant_fields[ctor] = sorted(all_keys)
assert 'value.entries.map' in source_function('mdata') and 'sort' not in source_function('mdata')
assert '("rhs", expr value.rhs)' in source_function('recursorRule')
assert all(x in serializer for x in ['nat value.startPos.byteIdx', 'nat value.stopPos.byteIdx',
                                    'nat position.byteIdx', 'nat endPosition.byteIdx', '.bool nondep'])
for forbidden in ['foldConsts', 'ptrEq', 'unsafeCast', 'toString value.type', 'IO.', 'Kernel.check', 'getEnv']:
    # Ignore prose in the initial comment; inspect implementation after namespace.
    assert forbidden not in serializer.split('namespace ',1)[1], forbidden
assert not re.search(r'(?m)^\s*(?:import|module|run_cmd|#eval)\b', lean + serializer)
assert 'Json.compress' not in lean and 'IO.' not in lean

cases = []
vectors = [
    ('empty', b'', 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855'),
    ('abc', b'abc', 'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad'),
    ('multi-block standard', b'abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq',
     '248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1'),
    ('million a', b'a'*1000000, 'cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0')]
for label, raw, expected in vectors:
    actual = sha_model(raw)
    cases.append(dict(case='SHA known-answer '+label, passed=actual == expected == hashlib.sha256(raw).hexdigest(),
                      input_bytes=len(raw), digest=actual))
for length in list(range(131)) + [255,256,257,511,512,513,1024,4096]:
    raw = bytes((i*37+11) % 256 for i in range(length))
    expected = hashlib.sha256(raw).hexdigest()
    cases.append(dict(case='SHA boundary '+str(length), passed=sha_model(raw) == expected,
                      input_bytes=length, digest=expected))
samples = [None, True, False, '', '\\"/', ''.join(chr(i) for i in range(32)),
           '\x7f\x80\u07ff\u0800\ud7ff\ue000\uffff\U00010000\U0010ffff',
           {'z':'last','a':'first','λ':'unicode','😀':'astral','\n':'control'},
           ['duplicate-preserving metadata', [['str',['anonymous'],'a'],['str',['anonymous'],'a']]],
           {'nested':[True,None,{'b':'\b','f':'\f','t':'\t'}]}]
samples += [chr(i) for i in range(128)]
for i, value in enumerate(samples):
    expected = json.dumps(value, ensure_ascii=False, separators=(',', ':'), sort_keys=True, allow_nan=False)
    actual = canonical_model(value)
    raw = actual.encode('utf-8')
    cases.append(dict(case='canonical scalar/structure '+str(i), passed=actual == expected and
                      sha_model(raw) == hashlib.sha256(raw).hexdigest(), canonical=actual))
for value in [0, -1, 1.0, float('inf'), float('-inf'), float('nan'), '\ud800', '\udfff']:
    try: canonical_model(value); passed = False
    except (ValueError, UnicodeError): passed = True
    cases.append(dict(case='canonical reject '+repr(value), passed=passed))


def sample(kind):
    if isinstance(kind,list): return []
    if kind == 'String': return 'λ\t'
    if kind == 'Bool': return False
    if kind in ('Nat','UInt32'): return '0'
    if kind == 'Int': return '-1'
    if kind in m.ENUMS: return m.GRAMMAR[kind][0]
    if kind in m.RECORDS: return {k:sample(t) for k,t in m.GRAMMAR[kind].items()}
    if kind == 'MData': return []
    tag = {'Name':'anonymous','Level':'zero','Expr':'sort','Syntax':'missing','SourceInfo':'none'}.get(kind,
                           next(iter(m.GRAMMAR[kind])))
    return [tag] + [sample(x) for x in m.GRAMMAR[kind][tag]]


for kind, grammar in m.GRAMMAR.items():
    if kind in m.RECORDS or kind in m.ENUMS or kind == 'MData': continue
    for tag, children in grammar.items():
        value = [tag] + [sample(x) for x in children]
        m.validate(kind,value)
        raw = canonical_model(value)
        cases.append(dict(case='grammar constructor '+kind+'.'+tag,
            passed=raw == m.canonical(value) and sha_model(raw.encode()) == hashlib.sha256(raw.encode()).hexdigest()))

summary = dict(schema='native_theorem_codec_source_fixtures_v1', cases=cases,
    total=len(cases), passed=sum(x['passed'] for x in cases), failed=[x for x in cases if not x['passed']],
    source_constructor_coverage=coverage, constant_fields=constant_fields,
    Lean_executed=False, tested_model='Python transcription compared with independent hashlib and canonical json',
    actual_Lean_known_answer_execution_required=True, full_port_complete=False)
with Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/native-explicit-theorem-bindings-codec-independent-v3/codec-author-rerun.json').open('x') as f:
    json.dump(summary,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({k:summary[k] for k in ['total','passed','failed']},indent=2))
if summary['failed']: raise SystemExit(1)
