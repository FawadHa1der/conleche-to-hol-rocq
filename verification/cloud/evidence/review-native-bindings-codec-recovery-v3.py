"""Repository-only independent source review; no Lean or actual environment reads.

The old review has result JSON but no terminal collection. Its six files remain
unchanged. This recovery uses exclusive new files and reruns only pure Python.
"""
from pathlib import Path
import ast
import copy
import builtins
import hashlib
import json
import math
import os
import re
import stat
import sys
import types

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
OUT = C / 'evidence/native-explicit-theorem-bindings-codec-independent-v3'
OLD = C / 'evidence/native-explicit-theorem-bindings-codec-independent-v1'
BIND = C / 'evidence/native-explicit-theorem-emitter-bindings-source-v1'
CODEC = C / 'evidence/native-explicit-theorem-codec-source-v1'
SPEC = C / 'evidence/native-explicit-theorem-audit-source-v1'
OUT.mkdir(exist_ok=False)
checked = {}
prohibited = []


def audit(event, args):
    if event == 'open' and isinstance(args[0], (str, bytes, os.PathLike)):
        p = Path(os.fsdecode(args[0])).absolute()
        mode = args[1] or ''
        flags = args[2] if len(args) > 2 else 0
        write = any(c in mode for c in 'wax+') or flags & (os.O_WRONLY | os.O_RDWR | os.O_CREAT)
        allowed = p.is_relative_to(OUT) if write else p.is_relative_to(ROOT)
        if not allowed:
            prohibited.append({'event': event, 'path': str(p), 'write': bool(write)})
            raise RuntimeError('prohibited nonrepository read or nonreview write')
    if event.startswith(('subprocess.', 'socket.')) or event in ('os.system', 'os.fork', 'os.posix_spawn'):
        prohibited.append({'event': event})
        raise RuntimeError('prohibited process/network action')


sys.addaudithook(audit)


def signature(s):
    return [s.st_dev, s.st_ino, s.st_mode, s.st_nlink, s.st_size, s.st_mtime_ns, s.st_ctime_ns]


def read(path, expected=None, size=None):
    p = Path(path)
    if not p.is_absolute():
        p = ROOT / p
    assert p.is_relative_to(ROOT) and p.resolve() == p
    before = p.lstat()
    assert stat.S_ISREG(before.st_mode)
    raw = p.read_bytes()
    assert signature(before) == signature(p.lstat())
    sha = hashlib.sha256(raw).hexdigest()
    assert expected is None or sha == expected, str(p)
    assert size is None or len(raw) == size, str(p)
    checked[str(p)] = {'sha256': sha, 'bytes': len(raw)}
    return raw


def doc(path, expected=None):
    return json.loads(read(path, expected))


def write(name, value):
    with (OUT / name).open('x') as f:
        json.dump(value, f, indent=2, sort_keys=True, allow_nan=False)
        f.write('\n')


def bind_map(files, relative_base=ROOT):
    for path, row in files.items():
        p = Path(path)
        if not p.is_absolute():
            p = relative_base / p
        read(p, row if isinstance(row, str) else row['sha256'], None if isinstance(row, str) else row.get('bytes'))


binding = doc(C / 'native-explicit-theorem-emitter-bindings-source-v1.json',
              '9ecde3f418e832ebcc3ae360e8f4ddbd9fab6547c17f6da8f7596e734c069964')
codec = doc(C / 'native-explicit-theorem-codec-source-v1.json',
            '2ccc08ad6d3707aef3174f50ac6c8747fbd0016bf0cb9553c624fedee97a13d5')
for base in (BIND, CODEC):
    bind_map(doc(base / 'manifest.json')['files'])
    bind_map(doc(base / 'input-pins.json')['files'])
    read(base / 'source-freeze.json')
prior = doc(OLD / 'static-input-checks.json')
bind_map(prior['checked_files'])
prior_files = {str(p): {'bytes': p.stat().st_size, 'sha256': hashlib.sha256(read(p)).hexdigest()}
               for p in sorted(OLD.iterdir()) if p.is_file()}
prior_bind = doc(OLD / 'bindings-author-rerun.json')
prior_codec = doc(OLD / 'codec-author-rerun.json')
assert prior_bind['total'] == prior_bind['passed'] == 239
assert prior_codec['total'] == prior_codec['passed'] == 342 and prior_codec['failed'] == []
write('recovery-diagnosis.json', {
    'schema': 'native_bindings_codec_interrupted_review_recovery_v2',
    'old_files_preserved': prior_files,
    'old_results_passing': {'bindings': 239, 'codec': 342},
    'old_exact_tool_terminal_collection_present': False,
    'old_tool_exit_claimed': False,
    'rerun_reason': 'Retained result JSON lacks exact terminal collection after interruption.',
    'reviewer_search_syntax_error': {
        'tool_chunk_id': '9c141e',
        'kind': 'rg regular expression parse error before search',
        'diagnostic': 'unclosed character class at @[[]',
        'proof_or_test_attempt': False,
        'corrected_search_chunk_id': 'fc440f'},
    'actual_Lean_execution': False, 'full_port_complete': False})

namespaces = {}
transforms = []
for filename in ('emitter-bindings-author-rerun.py', 'codec-author-rerun.py'):
    raw = read(OLD / filename)
    text = raw.decode()
    count = text.count(str(OLD))
    assert count == 1
    changed = text.replace(str(OLD), str(OUT))
    target = OUT / filename
    with target.open('x') as f:
        f.write(changed)
    transforms.append({'old': str(OLD / filename), 'new': str(target),
                       'only_change': 'exclusive output directory literal', 'replacements': count,
                       'old_sha256': hashlib.sha256(raw).hexdigest(),
                       'new_sha256': hashlib.sha256(changed.encode()).hexdigest()})
    ns = {'__name__': '__main__', '__file__': str(target)}
    exec(compile(changed, str(target), 'exec', dont_inherit=True), ns)
    namespaces[filename] = ns
write('rerun-transform.json', transforms)
ns = namespaces['codec-author-rerun.py']
bs = namespaces['emitter-bindings-author-rerun.py']
lean = read(CODEC / 'CanonicalHash.lean').decode()
serializer = read(CODEC / 'StructuralJson.lean').decode()
bindings = read(BIND / 'EmitterBindings.lean').decode()

cases = []


def check(label, value, category):
    assert value, label
    cases.append({'case': label, 'passed': True, 'category': category})


def squash(value):
    return re.sub(r'\s+', '', value)


def exact_fragment(source, fragment):
    return squash(fragment) in squash(source)


# These independent source predicates inspect argument routing, not just a
# constructor/field census. Mutations change operands without changing names.
routes = [
    ('name str', 'tag "str" #[name prefix, .str part]', 'name prefix, .str part', 'name prefix, .str ""'),
    ('name num', 'tag "num" #[name prefix, nat part]', 'name prefix, nat part', 'name prefix, nat 0'),
    ('level max', 'tag "max" #[level left, level right]', 'level left, level right', 'level right, level left'),
    ('level imax', 'tag "imax" #[level left, level right]', 'level left, level right', 'level right, level left'),
    ('source original', 'tag "original" #[substring leading, nat position.byteIdx, substring trailing, nat endPosition.byteIdx]',
     'substring leading, nat position.byteIdx, substring trailing, nat endPosition.byteIdx',
     'substring trailing, nat position.byteIdx, substring leading, nat endPosition.byteIdx'),
    ('source synthetic', 'tag "synthetic" #[nat position.byteIdx, nat endPosition.byteIdx, .bool canonical]',
     'nat position.byteIdx, nat endPosition.byteIdx', 'nat endPosition.byteIdx, nat position.byteIdx'),
    ('syntax ident', 'tag "ident" #[sourceInfo info, substring rawValue, name value, .arr (resolved.map preresolved).toArray]',
     'substring rawValue', 'substring default'),
    ('expr app', 'tag "app" #[expr function, expr argument]', 'expr function, expr argument', 'expr argument, expr function'),
    ('expr lambda', 'tag "lam" #[name display, expr domain, expr body, binderInfo info]',
     'expr domain, expr body', 'expr body, expr domain'),
    ('expr forall', 'tag "forallE" #[name display, expr domain, expr body, binderInfo info]',
     'expr domain, expr body', 'expr body, expr domain'),
    ('expr let', 'tag "letE" #[name display, expr type, expr value, expr body, .bool nondep]',
     'expr type, expr value', 'expr value, expr type'),
    ('expr metadata', 'tag "mdata" #[mdata data, expr value]', 'mdata data', '.arr #[]'),
    ('expr projection', 'tag "proj" #[name typeName, nat index, expr value]', 'nat index', 'nat 0'),
    ('extern inline', 'tag "inline" #[name backend, .str pattern]', '.str pattern', '.str ""'),
    ('extern standard', 'tag "standard" #[name backend, .str symbol]', '.str symbol', '.str ""'),
    ('option some', 'tag "some" #[name value]', 'name value', 'name .anonymous')]
for label, fragment, before, after in routes:
    check('route exact: ' + label, exact_fragment(serializer, fragment), 'source positive')
    changed = serializer.replace(fragment, fragment.replace(before, after))
    assert changed != serializer
    check('route mutation refused: ' + label, not exact_fragment(changed, fragment), 'source negative')

keys = re.findall(r'\("(\w+)",\s*([a-zA-Z.]+)\s+value\.(\w+)', serializer)
for key, encoder, field in keys:
    check('record projection: ' + key + '/' + encoder, key == field, 'source positive')
check('metadata preserves entries and order', 'value.entries.map' in serializer and
      'sort' not in ns['source_function']('mdata'), 'source positive')
check('recursor RHS expression retained', '("rhs", expr value.rhs)' in serializer, 'source positive')
check('all function/constructor field checks reproduced', len(ns['coverage']) == 14 and len(ns['constant_fields']) == 8,
      'source positive')

critical = [
    ('padding byte', 'let mut padded := input.data.push 128'),
    ('padding count', 'let zeros := (56 + 64 - ((length + 1) % 64)) % 64'),
    ('length reject', 'if length ≥ 2 ^ 61 then throw'),
    ('length endian', 'UInt8.ofNat (((length * 8) / 2 ^ (8 * (7 - i))) % 256)'),
    ('byte endian', '(b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3'),
    ('word recurrence', 'small1 words[i - 2]! + words[i - 7]! + small0 words[i - 15]! + words[i - 16]!'),
    ('round T1', 'h + large1 e + choose e f g + roundConstants[i]! + words[i]!'),
    ('round T2', 'large0 a + majority a b c'),
    ('word rotate', '(x >>> amount) ||| (x <<< (32 - amount))'),
    ('hex order', '(value.toNat / 16 ^ (7 - i)) % 16'),
    ('UTF8 source', 'sha256Bytes input.toUTF8'),
    ('reject JSON number', '| .num _ => throw "Numeric JSON is forbidden; use canonical decimal strings"')]
for label, fragment in critical:
    check('algorithm source: ' + label, exact_fragment(lean, fragment), 'source positive')
    changed = lean.replace(fragment, 'MUTATED')
    assert changed != lean
    check('algorithm mutation refused: ' + label, not exact_fragment(changed, fragment), 'source negative')

for length in [0, 1, 55, 56, 57, 63, 64, 65, 119, 120, 127, 128, 2**32 - 1, 2**61 - 1]:
    zeros = (56 + 64 - ((length + 1) % 64)) % 64
    end = bytes(((length * 8) // 2**(8*(7-i))) % 256 for i in range(8))
    check('virtual padding ' + str(length), 0 <= zeros < 64 and
          (length + 1 + zeros + 8) % 64 == 0 and end == (length*8).to_bytes(8, 'big'),
          'independent arithmetic model')
class Oversize:
    def __len__(self): return 2**61
try:
    ns['sha_model'](Oversize())
    raise AssertionError('oversize accepted')
except ValueError:
    check('oversize guard before data access', True, 'model negative')
for value in [bytes([0, 1, 2, 3]), bytes([255, 128, 1, 0]), bytes(range(256))[::-1],
              bytes([128]) + bytes(55), bytes(55) + bytes([128]), bytes(range(64))*3]:
    check('independent SHA bytes ' + hashlib.sha256(value).hexdigest()[:12],
          ns['sha_model'](value) == hashlib.sha256(value).hexdigest(), 'model positive')
original_k = ns['K'][:]
for i in [0, 31, 63]:
    ns['K'][i] ^= 1
    check('round constant mutation detected ' + str(i),
          ns['sha_model'](b'independent endian and round-constant sentinel') !=
          hashlib.sha256(b'independent endian and round-constant sentinel').hexdigest(), 'model negative')
    ns['K'][:] = original_k

samples = [
    {'\ue000': 'BMP', '\U00010000': 'astral', 'a': 'prefix', 'aa': 'longer'},
    {'é': 'composed', 'e\u0301': 'decomposed', '\x00': '\x1f'},
    ['\u2028\u2029', '/', '\b\t\f', '\x00\x0b\x1f'],
    {'nested': [{'': ''}, [True, False, None], [['duplicate', 'x'], ['duplicate', 'y']]]}]
for i, value in enumerate(samples):
    actual = ns['canonical_model'](value)
    expected = json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(',', ':'), allow_nan=False)
    check('independent canonical ' + str(i), actual == expected, 'model positive')
    check('canonical UTF8 digest ' + str(i), ns['sha_model'](actual.encode()) ==
          hashlib.sha256(expected.encode()).hexdigest(), 'model positive')
for value in ['é'*32, '😀'*16, '\ud800'*64, '0'*31+'\u200b'+'0'*32, 'a'*64+'\r']:
    check('hex channel rejects non-ASCII or extra byte ' + repr(value[:4]), not bs['hex64'](value), 'model negative')
check('seven exact channel names', bs['NAMES'] == binding['environment_names'] and
      len(set(bs['NAMES'])) == 7 and bindings.count('IO.getEnv') == 1, 'source positive')
check('echo bindings do not claim observations', binding['externally_echoed_bindings_are_observations'] is False and
      binding['observed_values'] is None and binding['provider_table_and_completeness_authenticated'] is False,
      'scope positive')
check('no old grammar or import change', binding['M1_grammar_delta'] == codec['M1_grammar_delta'] == [] and
      binding['import_delta'] == codec['import_delta'] == [], 'scope positive')

write('independent-results.json', {'schema': 'native_bindings_codec_independent_fixtures_v2',
    'cases': cases, 'total': len(cases), 'passed': len(cases),
    'Lean_executed': False, 'model_tests_not_Lean_verification': True,
    'full_port_complete': False})

# Owner-source spans are exact retained repository bytes. No path named inside
# their provenance records is dereferenced into a live distribution.
spans = []
span_specs = [
    (SPEC/'selected-nightly/Init/Prelude.lean',2990,3012,'Char scalar invariant'),
    (SPEC/'selected-nightly/Init/Prelude.lean',3696,3713,'String valid UTF8 and runtime overrides'),
    (SPEC/'selected-nightly/Init/Prelude.lean',3770,3788,'Raw substring byte offsets'),
    (SPEC/'selected-nightly/Init/Prelude.lean',5025,5061,'SourceInfo exact fields'),
    (SPEC/'selected-nightly/Init/Prelude.lean',5128,5191,'Syntax and Preresolved constructors'),
    (SPEC/'selected-nightly/Lean/Declaration.lean',46,50,'ReducibilityHints'),
    (SPEC/'selected-nightly/Lean/Declaration.lean',91,145,'Constant common and value records'),
    (SPEC/'selected-nightly/Lean/Declaration.lean',239,278,'Inductive metadata'),
    (SPEC/'selected-nightly/Lean/Declaration.lean',306,359,'Constructor and recursor metadata'),
    (SPEC/'selected-nightly/Lean/Declaration.lean',389,416,'Quotient and ConstantInfo variants'),
    (SPEC/'selected-nightly/Lean/Data/KVMap.lean',18,25,'DataValue constructors'),
    (SPEC/'selected-nightly/Lean/Data/KVMap.lean',64,73,'Ordered KVMap entries'),
    (SPEC/'selected-nightly/Lean/Compiler/ExternAttr.lean',19,26,'ExternEntry'),
    (SPEC/'selected-nightly/Lean/Compiler/CSimpAttr.lean',18,24,'CSimpEntry'),
    (C/'evidence/native-tool-observer-interface-v1/sources/conagua/Lean/Data/Json/Basic.lean',185,193,'Json constructors'),
    (C/'evidence/native-explicit-e7-source-capture-v3/sources/nightly/Init/Data/UInt/Basic.lean',470,510,'UInt32 bit operations and reduced shift amount'),
    (C/'evidence/native-explicit-e7-source-capture-v3/sources/nightly/Init/Data/UInt/BasicAux.lean',216,235,'UInt32 modular addition and subtraction'),
    (C/'evidence/native-explicit-e7-source-capture-v3/sources/nightly/Init/Data/String/Defs.lean',75,82,'String UTF8 conversion')]
for path, begin, end, purpose in span_specs:
    raw = read(path)
    lines = raw.decode().splitlines(keepends=True)
    selected = ''.join(lines[begin-1:end])
    spans.append({'path': str(path), 'source_sha256': hashlib.sha256(raw).hexdigest(),
                  'start_line': begin, 'end_line': end, 'purpose': purpose,
                  'text': selected, 'span_sha256': hashlib.sha256(selected.encode()).hexdigest()})
write('owner-source-spans.json', spans)
for path, row in list(checked.items()):
    read(path, row['sha256'], row['bytes'])
assert not prohibited
write('checked-inputs.json', {'schema': 'native_bindings_codec_recovery_input_pins_v2',
    'files': checked, 'count': len(checked), 'all_old_and_author_inputs_unchanged': True,
    'repository_only': True, 'prohibited_access_attempts': prohibited,
    'actual_Lean_execution': False, 'full_port_complete': False})
print(json.dumps({'author_bindings': 239, 'author_codec': 342,
                  'independent': len(cases), 'checked_files': len(checked),
                  'prohibited_accesses': len(prohibited), 'full_port_complete': False}), flush=True)
