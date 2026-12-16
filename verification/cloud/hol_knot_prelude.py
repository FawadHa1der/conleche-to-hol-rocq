"""Source, typed theorem and primitive definition checks for knot row 1368.

The caller must authenticate the replay, source, raw run log and adjacent
decoded kernel states. The line binding is a generated ML term, with no
original HOL quotation. Derive the independent term from the upstream bytes.
"""
from functools import lru_cache
import hashlib
import json
from pathlib import Path

from check_hol_stage2_delta import check_declaration
import hol_knot_audit as audit
import hol_knot_sources as base
import hol_knot_tail_sources as tail
from hol_stage2_inductives import _app, _eq, _fun, _type
from hol_stage2_linux_audit_v1 import BOOL, Decoder, _alpha, _same_terms, _term, require

ROW = 1368
UNIT = 'Source_prelude_bytes'
SOURCE = base.ROOT / 'hol-light/source_prelude_bytes.ml'
SOURCE_SHA = 'f115ce4a4ed1d2f1505cf692fb58c417a7c717b6639a959f9084d070b428bbe4'
PIN = base.ROOT.parent / 'upstream-con-leche/pins/leanprover-lean4-v4.35.0.prelude.ndjson'
LINES, CHUNKS = 'source_builtinPreludeLines', 'source_builtinPreludeChunks'
LINE_THM = UNIT + '.SOURCE_BUILTIN_PRELUDE_LINES'
CHUNK_THM = UNIT + '.SOURCE_BUILTIN_PRELUDE_CHUNKS'
QUOTE = r'source_builtinPreludeChunks=MAP (\l:num list. APPEND l [10]) source_builtinPreludeLines'
NUM = _type('num')
LINE = _type('list', NUM)
TABLE = _type('list', LINE)


def split(data):
    # Split on byte 10 alone, preserving UTF-8 bytes and final LF framing.
    require(type(data) is bytes and len(data) == 15700 and data.endswith(b'\n')
            and hashlib.sha256(data).hexdigest() == tail.PRELUDE, 'wrong upstream prelude')
    lines = data.split(b'\n')[:-1]
    require(len(lines) == 253 and sum(map(len, lines)) == 15447, 'wrong line boundaries')
    return lines


def source_bindings(ml, data):
    """Check the exact original generated ML or its independently staged copy."""
    require(hashlib.sha256(ml).hexdigest() == SOURCE_SHA, 'wrong generated ML')
    lines = split(data)
    table = b';\n  '.join(b'[' + b';'.join(str(b).encode() for b in row) + b']' for row in lines)
    require(ml.count(b' let bytes=[\n  ' + table + b'] in\n') == 1, 'wrong ML byte table')
    source, plain = base.source_text(ml, UNIT)
    exports, bindings, types = tail.direct(dict(unit=UNIT, order=ROW, export_arrays=[],
                                                standard_export_array_found=False), source, plain)
    first, second = bindings
    require(not exports and not types and first['name'] == LINE_THM and first['head'] == LINES
            and first['generated_byte_table'] == dict(lines=253, bytes=15700, sha256=tail.PRELUDE)
            and second['name'] == CHUNK_THM and second['head'] == CHUNKS
            and second['quotation'] == QUOTE and second['quotation_sha256'] == tail.sha(QUOTE),
            'changed prelude declarations')
    return bindings


def select(prior, inputs, pin=PIN):
    """Verify row 1368 against the supplied prefix and bind both source inputs."""
    plan = base.select(ROW, ROW, prior, inputs, segment=tail)
    data = base.read(pin, tail.PRELUDE, inputs)
    bindings = source_bindings(base.read(SOURCE, SOURCE_SHA, inputs), data)
    row, = plan['ordered_sources']
    require(row['unit'] == UNIT and row['source']['sha256'] == row['source']['historical_sha256'] == SOURCE_SHA
            and base.local(row['source']['path']) == SOURCE and bindings == plan['expected_exact_declaration_bindings']
            and not plan['expected_exact_exports'] and not plan['expected_type_bindings'],
            'wrong prelude source plan')
    for checker in (__file__, audit.__file__):
        path = str(Path(checker).resolve())
        digest = hashlib.sha256(Path(path).read_bytes()).hexdigest()
        require(inputs.setdefault(path, digest) == digest, 'conflicting prelude checker')
        plan['inputs'][path] = digest
    plan['inputs'][str(pin)] = tail.PRELUDE
    return plan


@lru_cache(maxsize=256, typed=True)
def numeral(n):
    """Canonical HOL small numeral. Zero has no BIT0 wrapper."""
    require(type(n) is int and 0 <= n < 256, 'expected one byte')
    result = ('c', '_0', NUM)
    for shift in reversed(range(n.bit_length())):
        bit = 'BIT1' if (n >> shift) & 1 else 'BIT0'
        result = _app(('c', bit, _fun(NUM, NUM)), result)
    return _app(('c', 'NUMERAL', _fun(NUM, NUM)), result)


def list_term(field, values):
    ty = _type('list', field)
    tail_term = ('c', 'NIL', ty)
    cons = ('c', 'CONS', _fun(field, ty, ty))
    for value in reversed(values):
        tail_term = _app(cons, value, tail_term)
    return tail_term


def equations(data):
    """Both independent typed declarations, before converting binders to indices."""
    lines = [list_term(NUM, [numeral(b) for b in line]) for line in split(data)]
    head = ('c', LINES, TABLE)
    x = ('v', 'l', LINE)
    append = ('c', 'APPEND', _fun(LINE, LINE, LINE))
    fn = ('l', x, _app(append, x, list_term(NUM, [numeral(10)])))
    mapping = ('c', 'MAP', _fun(_fun(LINE, LINE), TABLE, TABLE))
    return (_eq(TABLE, head, list_term(LINE, lines)),
            _eq(TABLE, ('c', CHUNKS, TABLE), _app(mapping, fn, head)))


def _atom(name):
    data = name.encode()
    return str(len(data)).encode() + b':' + data


@lru_cache(maxsize=64)
def _encode_type(ty):
    kind, name, args = ty
    require(kind == 'con', 'expected a ground type')
    return b't' + _atom(name) + b'[' + b''.join(map(_encode_type, args)) + b']'


@lru_cache(maxsize=64)
def _leaf(tree):
    kind, name, ty = tree
    require(kind in ('c', 'v'), 'expected a typed atom')
    return kind.encode() + _atom(name) + _encode_type(ty)


def serialize(tree):
    """Emit native_export_term bytes in linear time without deep recursion."""
    buf = bytearray()
    work = [tree]
    while work:
        node = work.pop()
        if isinstance(node, bytes):
            buf.extend(node)
        elif node[0] in ('a', 'l'):
            buf.extend(b'a(' if node[0] == 'a' else b'l(')
            work.extend((b')', node[2], b')(', node[1]))
        else:
            buf.extend(_leaf(node))
    return bytes(buf)


def _check_scheme(state):
    """Check every type and constant instance in the independent syntax."""
    for name, arity in [('bool', 0), ('num', 0), ('fun', 2), ('list', 1)]:
        require(state['types'].get(name) == arity, 'wrong prelude type ' + name)
    constants = state['constants']
    require(constants.get(LINES) == constants.get(CHUNKS) == TABLE, 'wrong prelude constant type')
    for name, ty in [('=', _fun(TABLE, TABLE, BOOL)), ('_0', NUM),
                     ('NUMERAL', _fun(NUM, NUM)), ('BIT0', _fun(NUM, NUM)), ('BIT1', _fun(NUM, NUM)),
                     ('NIL', LINE), ('NIL', TABLE), ('CONS', _fun(NUM, LINE, LINE)),
                     ('CONS', _fun(LINE, TABLE, TABLE)), ('APPEND', _fun(LINE, LINE, LINE)),
                     ('MAP', _fun(_fun(LINE, LINE), TABLE, TABLE))]:
        require(name in constants, 'missing prelude constant ' + name)
        Decoder.instance(constants[name], ty)


def _same_ground(left, right):
    """The large term has no binders. Compare every node without tuple recursion."""
    stack = [(left, right)]
    while stack:
        x, y = stack.pop()
        if y[0] == 'a':
            require(type(x) is tuple and len(x) == 3 and x[0] == 'a', 'wrong line application')
            stack.extend(((x[2], y[2]), (x[1], y[1])))
        else:
            require(y[0] == 'c' and x == y, 'wrong line constant or type')


def check_declarations(state, rows, declarations, data):
    """Check named theorem encodings against both consecutive primitive rows.

    rows are in kernel order, newest first. Each entry must have been decoded
    by validate_full_state. Both heads have zero arguments, so each primitive
    definition must be the entire equation, including the constant type.
    """
    require(list(declarations) == [LINE_THM, CHUNK_THM] and len(rows) == 2,
            'wrong prelude declaration sequence')
    _check_scheme(state)
    lines, chunks = equations(data)
    chunk_row, line_row = rows
    serialized = serialize(lines)
    # Binding-free means native serialization is canonical. Exact bytes
    # check the named theorem without decoding this multi-megabyte term twice.
    require(declarations[LINE_THM] == line_row['hex'] == serialized.hex(),
            'wrong named or primitive line equation')
    require(line_row['free_variables'] == chunk_row['free_variables'] == 0,
            'open prelude primitive equation')
    audit._direct_head(LINES, line_row['alpha'], TABLE)
    _same_ground(line_row['alpha'], lines)
    # The chunk term has one lambda. Allow alpha conversion, never a change
    # to the newline numeral, list order, mapping function or input constant.
    raw = declarations[CHUNK_THM]
    named = _term(raw, state['types'], state['constants'], 0)
    primitive = _term(chunk_row['hex'], state['types'], state['constants'], 0)
    require(named['alpha'] == chunk_row['alpha'] == primitive['alpha'] == _alpha(chunks),
            'wrong named or primitive chunk equation')
    audit._direct_head(CHUNKS, named['alpha'], TABLE)
    check_declaration(CHUNKS, 'new_definition', raw, primitive['alpha'][2], state)
    return dict(lines=253, bytes=15700, upstream_sha256=tail.PRELUDE,
                lines_equation_bytes=len(serialized), lines_equation_sha256=hashlib.sha256(serialized).hexdigest(),
                chunks_equation_sha256=named['sha256'], full_port_complete=False, proof_acceptance=False)


def check_delta(old, new, declarations, data):
    """For an isolated source load, check every change to the two decoded states."""
    require(not audit._extension(old, new, 'type_rows') and old['types'] == new['types'],
            'unexpected prelude type registration')
    require(audit._extension(old, new, 'constant_rows') == [(CHUNKS, TABLE), (LINES, TABLE)]
            and LINES not in old['constants'] and CHUNKS not in old['constants']
            and new['constants'] == {**old['constants'], LINES: TABLE, CHUNKS: TABLE},
            'unexpected prelude constant registration')
    for kind in ('AXIOM', 'REWRITE'):
        _same_terms(old['terms'][kind], new['terms'][kind], 'changed ' + kind)
    defs = new['terms']['DEFINITION']
    _same_terms(old['terms']['DEFINITION'], defs[2:], 'changed earlier definitions')
    return check_declarations(new, defs[:2], declarations, data)


# Retain the actual closed named conclusions. The generated table is never
# fabricated as a source quotation. Only the chunk declaration is reparsed.
# Native_export_term's repeated string concatenation along 632 CONS nodes
# would copy long prefixes many times. Stream the identical grammar instead.
OBSERVER = r'''
open Hol_fast

let encode_prelude tm =
  let b = Buffer.create 8192 in
  let atom kind s ty =
    Buffer.add_char b kind;
    Buffer.add_string b (Native_foundation_export_audit.native_export_atom s);
    Buffer.add_string b (Native_foundation_export_audit.native_export_type ty) in
  let rec write = function
    | Var (s,t) -> atom 'v' s t
    | Const (s,t) -> atom 'c' s t
    | Comb (f,x) -> binary "a(" f x
    | Abs (v,x) -> binary "l(" v x
  and binary prefix f x =
    Buffer.add_string b prefix;
    write f;
    Buffer.add_string b ")(";
    write x;
    Buffer.add_char b ')' in
  write tm;
  let digits = "0123456789abcdef" in
  String.init (2 * Buffer.length b)
    (fun i ->
      let k = Char.code (Buffer.nth b (i / 2)) in
      digits.[if i mod 2 = 0 then k lsr 4 else k land 15])

let () =
  let check th =
    let tm = concl th in
    if hyp th <> [] || frees tm <> [] then failwith "open prelude declaration";
    tm in
  let lines = check Source_prelude_bytes.SOURCE_BUILTIN_PRELUDE_LINES in
  let chunks = check Source_prelude_bytes.SOURCE_BUILTIN_PRELUDE_CHUNKS in
  let parsed = parse_term @@CHUNK_QUOTE@@ in
  if frees parsed <> [] || not (aconv parsed chunks) then failwith "wrong prelude chunk";
  Printf.printf "HBYTES_GENERATED\tSource_prelude_bytes.SOURCE_BUILTIN_PRELUDE_LINES\t0\t0\t%s\n%!"
    (encode_prelude lines);
  Printf.printf "HBYTES_QUOTED\tSource_prelude_bytes.SOURCE_BUILTIN_PRELUDE_CHUNKS\t0\t0\t%s\t%s\n%!"
    (encode_prelude parsed) (encode_prelude chunks)
'''


def observer():
    return OBSERVER.replace('@@CHUNK_QUOTE@@', json.dumps(QUOTE)).encode()


def observations(state, records):
    """Consume exactly the two HBYTES_ records at the authenticated load site."""
    require(len(records) == 2, 'wrong prelude event count')
    generated, quoted = records
    require(len(generated) == 5 and generated[:4] == ['HBYTES_GENERATED', LINE_THM, '0', '0']
            and len(quoted) == 6 and quoted[:4] == ['HBYTES_QUOTED', CHUNK_THM, '0', '0'],
            'wrong prelude events')
    parsed = _term(quoted[4], state['types'], state['constants'], 0)
    actual = _term(quoted[5], state['types'], state['constants'], 0)
    require(parsed['alpha'] == actual['alpha'], 'wrong independently parsed chunk equation')
    return {LINE_THM: generated[4], CHUNK_THM: quoted[5]}


def preview(pin=PIN):
    rows = json.loads(base.read(base.PLAN, base.PLAN_SHA256, {}))['ordered_units']
    plan = select(tail.planned_prefix(rows, ROW), {}, pin)
    lines, chunks = equations(base.read(pin, tail.PRELUDE, {}))
    raw = serialize(lines)
    return dict(row=ROW, declarations=[r['name'] for r in plan['expected_exact_declaration_bindings']],
                upstream_sha256=tail.PRELUDE, lines_equation_bytes=len(raw),
                lines_equation_sha256=hashlib.sha256(raw).hexdigest(),
                chunks_equation_sha256=hashlib.sha256(serialize(chunks)).hexdigest(),
                observer_sha256=hashlib.sha256(observer()).hexdigest(),
                preview_only=True, full_port_complete=False, proof_acceptance=False)


if __name__ == '__main__':
    print(json.dumps(preview(), indent=2))
