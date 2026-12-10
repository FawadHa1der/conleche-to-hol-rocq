"""Pure stage2 log/full-state consistency consumer; no IO or launch authority.

The caller supplies the frozen contract bytes, the complete log text, and two
full-state row mappings.  A state has exactly TYPE, CONSTANT and TERM keys in
the same row format as hol_remaining100_contract_v1.validate_state:

  TYPE:     [index, UTF-8-name-hex, arity]
  CONSTANT: [index, UTF-8-name-hex, native_export_type-hex]
  TERM:     [AXIOM|DEFINITION|REWRITE, index, hypothesis-count, free-count,
             native_export_term-hex]

All entries are strings and indices are canonical zero-based naturals.  TERM
rows occur in the displayed kind order.  Caller authentication of both complete
state observations, the producer source/objects and the accepted Linux origin
is essential and is deliberately outside this module.  No observed delta or
Linux origin, registry, process, output or acceptance anchor is supplied here.

The retained thirteen-label producer does not serialize export/declaration/
witness hypotheses, nor an independently elaborated copy of the quoted source
terms.  This consumer checks the paired encodings and retains those limitations
explicitly; its result is never a theorem or runtime acceptance receipt.
"""

import hashlib
import json
import re


CONTRACT_SHA256 = '2d59cd998eb5f2449b3a5aded8e559fdf41d4bd478cfadccad82928102cae084'
PROTOCOL_LABELS = (
    'BEFORE AXIOM', 'PRESTATE PASS', 'EXPECTED', 'EXPORT',
    'DECLARATION EXPECTED', 'DECLARATION ACTUAL', 'REGISTRATION WITNESS',
    'AFTER AXIOM', 'NEW DEFINITION', 'NEW TYPE', 'NEW CONSTANT',
    'STATE DELTA', 'EXPORT AUDIT PASS',
)
BOOL = ('con', 'bool', ())
_NAT = r'(0|[1-9][0-9]*)'
_HEX = r'((?:[0-9a-f]{2})+)'
_NAME = r'([A-Za-z_][A-Za-z0-9_\'.]*)'
_PATTERNS = {
    'BEFORE AXIOM': _NAT + ' ' + _HEX,
    'PRESTATE PASS': 'source_axioms=3 definitions=' + _NAT + ' rewrites=' + _NAT + ' types=' + _NAT + ' constants=' + _NAT,
    'EXPECTED': _NAME + ' ' + _HEX,
    'EXPORT': _NAME + ' ' + _HEX,
    'DECLARATION EXPECTED': _NAME + ' ' + _HEX,
    'DECLARATION ACTUAL': _NAME + ' ' + _HEX,
    'REGISTRATION WITNESS': _NAME + ' ' + _HEX,
    'AFTER AXIOM': _NAT + ' ' + _HEX,
    'NEW DEFINITION': _NAT + ' ' + _HEX,
    'NEW TYPE': _NAT + ' ' + _HEX + ' ' + _NAT,
    'NEW CONSTANT': _NAT + ' ' + _HEX,
    'STATE DELTA': 'definitions_before=' + _NAT + ' definitions_after=' + _NAT + ' new_definitions=' + _NAT + ' new_constants=' + _NAT + ' new_types=' + _NAT + ' declaration_pairs=37 registration_witnesses=46 independent_delta_review_pending=true',
    'EXPORT AUDIT PASS': 'closed_exports=146 exactly_three_source_axioms=true state_delta_recorded=true',
}
_RECORD_PATTERNS = {
    label: re.compile(re.escape('[DYNAMIC RESTORE STAGE2 ' + label + '] ') + pattern, flags=re.ASCII)
    for label, pattern in _PATTERNS.items()
}


def require(value, message):
    if not value:
        raise ValueError(message)


def natural(value):
    require(isinstance(value, str) and re.fullmatch(r'0|[1-9][0-9]*', value),
            'noncanonical natural number')
    return int(value)


def unhex(value):
    require(isinstance(value, str) and re.fullmatch(r'(?:[0-9a-f]{2})+', value),
            'invalid lowercase even hexadecimal encoding')
    return bytes.fromhex(value)


def _sha(value):
    return hashlib.sha256(value).hexdigest()


def contract_from_bytes(raw):
    """Authenticate the original design contract without accessing its path."""
    require(isinstance(raw, bytes) and _sha(raw) == CONTRACT_SHA256,
            'wrong frozen stage2 audit contract bytes')
    data = json.loads(raw)
    require(data['protocol_labels'] == list(PROTOCOL_LABELS), 'protocol label contract differs')
    exports = data['exact_export_quotations']
    declarations = data['exact_declaration_quotations']
    witnesses = data['registration_witnesses']
    require(len(exports) == len({r['name'] for r in exports}) == 146, 'wrong exact export set')
    require(len(declarations) == len({r['unit'] + '.' + r['name'] for r in declarations}) == 37,
            'wrong exact declaration set')
    require(len(witnesses) == len(set(witnesses)) == 46, 'wrong exact registration witness set')
    require(all(r['expected_term_operation'] in ('identity', 'universal_close_free_variables')
                for r in declarations), 'unknown declaration closure rule')
    require(all(_sha(r['quotation'].encode()) == r['quotation_sha256'] for r in exports),
            'export quotation digest differs')
    require({(r['name'], r['arity']) for r in data['expected_new_types']} == {
        ('source_mode_memos', 0), ('source_cached_state', 0), ('source_major_branch', 0)},
        'wrong exact new type set')
    require(all(data[k] is None for k in (
        'Linux_prestate_counts', 'Linux_prestate_terms_receipt',
        'actual_Linux_constant_delta', 'actual_Linux_definition_delta')),
        'source contract contains substituted actual Linux anchors')
    # Historical runtime_acceptance fields include Mac-only identities/counts.
    # They are not imported as Linux obligations or current observations.
    return data


class Decoder:
    """Strict native_export grammar, extending the remaining100 pure decoder.

    Retains typed syntax trees as well as free variables so alpha-equivalence
    can be checked without treating binder spelling as a theorem difference.
    No HOL quotation parser, kernel or installed provider is imported.
    """

    def __init__(self, data, types, constants=None):
        self.data = data
        self.i = 0
        self.types = types
        self.constants = constants

    def char(self):
        require(self.i < len(self.data), 'truncated term/type encoding')
        result = chr(self.data[self.i])
        self.i += 1
        return result

    def expect(self, value):
        require(self.char() == value, 'wrong encoding delimiter')

    def atom(self):
        start = self.i
        while self.i < len(self.data) and 48 <= self.data[self.i] <= 57:
            self.i += 1
        size = natural(self.data[start:self.i].decode('ascii'))
        self.expect(':')
        value = self.data[self.i:self.i + size]
        require(len(value) == size, 'truncated atom')
        self.i += size
        return value.decode('utf-8')

    def ty(self):
        kind = self.char()
        require(kind in ('v', 't'), 'unknown type constructor encoding')
        name = self.atom()
        if kind == 'v':
            return ('var', name)
        self.expect('[')
        args = []
        while self.i < len(self.data) and self.data[self.i] != ord(']'):
            args.append(self.ty())
        self.expect(']')
        require(name in self.types and self.types[name] == len(args),
                'unregistered type or wrong arity')
        return ('con', name, tuple(args))

    @staticmethod
    def instance(schema, actual):
        work = [(schema, actual)]
        substitutions = {}
        while work:
            left, right = work.pop()
            if left[0] == 'var':
                require(left[1] not in substitutions or substitutions[left[1]] == right,
                        'inconsistent constant type instance')
                substitutions[left[1]] = right
            else:
                require(left[:2] == right[:2] and len(left[2]) == len(right[2]),
                        'wrong registered constant type')
                work.extend(zip(left[2], right[2]))

    def term(self):
        kind = self.char()
        if kind in ('v', 'c'):
            name = self.atom()
            ty = self.ty()
            variable = (name, ty)
            if kind == 'c':
                require(self.constants is not None and name in self.constants,
                        'unregistered term constant')
                self.instance(self.constants[name], ty)
            return ty, ({variable} if kind == 'v' else set()), (kind, name, ty)
        require(kind in ('a', 'l'), 'unknown term constructor encoding')
        self.expect('(')
        left_ty, left_free, left = self.term()
        self.expect(')')
        self.expect('(')
        right_ty, right_free, right = self.term()
        self.expect(')')
        if kind == 'a':
            require(left_ty[:2] == ('con', 'fun') and len(left_ty[2]) == 2 and
                    left_ty[2][0] == right_ty, 'ill-typed application')
            return left_ty[2][1], left_free | right_free, ('a', left, right)
        require(left[0] == 'v', 'abstraction binder is not a variable')
        require(self.types.get('fun') == 2, 'unregistered function type')
        return ('con', 'fun', (left_ty, right_ty)), right_free - {(left[1], left_ty)}, ('l', left, right)

    def finish(self):
        require(self.i == len(self.data), 'unexplained trailing term/type bytes')


def _alpha(tree, bound=()):
    kind = tree[0]
    if kind == 'v':
        variable = (tree[1], tree[2])
        for index, item in enumerate(reversed(bound)):
            if variable == item:
                return ('bound', index, tree[2])
        return ('free', tree[1], tree[2])
    if kind == 'c':
        return tree
    if kind == 'a':
        return ('a', _alpha(tree[1], bound), _alpha(tree[2], bound))
    variable = (tree[1][1], tree[1][2])
    return ('l', variable[1], _alpha(tree[2], bound + (variable,)))


def _term(encoded, types, constants, free=None):
    raw = unhex(encoded)
    parser = Decoder(raw, types, constants)
    ty, variables, tree = parser.term()
    parser.finish()
    require(ty == BOOL, 'non-boolean theorem conclusion')
    require(free is None or len(variables) == free, 'wrong theorem free-variable count')
    return {'hex': encoded, 'sha256': _sha(raw), 'free_variables': len(variables),
            'alpha': _alpha(tree)}


def _public_term(term):
    return {key: value for key, value in term.items() if key != 'alpha'}


def _same(left, right, message):
    require(left['alpha'] == right['alpha'], message)


def _same_terms(left, right, message):
    require(len(left) == len(right), message)
    for a, b in zip(left, right):
        _same(a, b, message)


def validate_full_state(rows):
    """Decode a complete caller-supplied state; this does not authenticate it."""
    require(isinstance(rows, dict) and set(rows) == {'TYPE', 'CONSTANT', 'TERM'},
            'wrong full-state keys')
    require(all(isinstance(rows[key], list) for key in rows), 'state rows must be lists')
    types = {}
    type_rows = []
    for i, row in enumerate(rows['TYPE']):
        require(isinstance(row, list) and len(row) == 3 and all(isinstance(v, str) for v in row)
                and row[0] == str(i), 'invalid type registry index/shape')
        name = unhex(row[1]).decode('utf-8')
        require(name not in types, 'duplicate type registry name')
        types[name] = natural(row[2])
        type_rows.append((name, types[name]))
    require(types.get('bool') == 0 and types.get('fun') == 2, 'missing/malformed bool or fun type')
    constants = {}
    constant_rows = []
    for i, row in enumerate(rows['CONSTANT']):
        require(isinstance(row, list) and len(row) == 3 and all(isinstance(v, str) for v in row)
                and row[0] == str(i), 'invalid constant registry index/shape')
        name = unhex(row[1]).decode('utf-8')
        require(name not in constants, 'duplicate constant registry name')
        parser = Decoder(unhex(row[2]), types)
        constants[name] = parser.ty()
        parser.finish()
        constant_rows.append((name, constants[name]))
    require(constants, 'empty constant registry')
    terms = {key: [] for key in ('AXIOM', 'DEFINITION', 'REWRITE')}
    phase = -1
    for row in rows['TERM']:
        require(isinstance(row, list) and len(row) == 5 and all(isinstance(v, str) for v in row),
                'invalid full-state theorem row shape')
        kind, index, hypotheses, free, encoded = row
        require(kind in terms and index == str(len(terms[kind])) and hypotheses == '0',
                'full-state theorem kind/index/hypotheses differ')
        current = tuple(terms).index(kind)
        require(current >= phase, 'full-state theorem kinds reordered')
        phase = current
        terms[kind].append(_term(encoded, types, constants, natural(free)))
    require(len(terms['AXIOM']) == 3, 'full state does not contain exactly three axioms')
    require(all(row['free_variables'] == 0 for row in terms['AXIOM']), 'open source axiom conclusion')
    return {'types': types, 'constants': constants, 'type_rows': type_rows,
            'constant_rows': constant_rows, 'terms': terms}


def _protocol_records(text):
    require(isinstance(text, str) and text and text.endswith('\n'), 'incomplete log framing')
    require('\r' not in text and '\x00' not in text, 'invalid log framing character')
    records = []
    other_lines = 0
    for line in text.split('\n')[:-1]:
        require(not any(marker in line for marker in (
            'Fatal error:', 'Error in included file', 'Exception:', 'DYNAMIC RESTORE STAGE2:')),
            'runtime failure marker in supplied log')
        if 'DYNAMIC RESTORE STAGE2' not in line:
            other_lines += 1
            continue
        matches = []
        for label in PROTOCOL_LABELS:
            match = _RECORD_PATTERNS[label].fullmatch(line)
            if match is not None:
                matches.append((label, match.groups()))
        require(len(matches) == 1, 'unknown, misplaced or malformed stage2 protocol record')
        records.append(matches[0])
    require(records, 'missing stage2 protocol records')
    return records, other_lines


def audit_log(log_text, contract_bytes, baseline_state, terminal_state):
    """Check exact protocol and full-state consistency, never promote acceptance.

    Non-stage2 log lines are counted but not authenticated here.  Lifecycle,
    registry, process status, quoted-term elaboration and source/byte provenance
    remain explicit caller/independent-review obligations.
    """
    contract = contract_from_bytes(contract_bytes)
    before = validate_full_state(baseline_state)
    after = validate_full_state(terminal_state)
    old = before['terms']
    current = after['terms']
    definition_delta = len(current['DEFINITION']) - len(old['DEFINITION'])
    require(definition_delta >= 18, 'missing declared definitions or negative definition delta')
    _same_terms(old['AXIOM'], current['AXIOM'], 'ordered source axiom conclusions changed')
    _same_terms(old['DEFINITION'], current['DEFINITION'][definition_delta:],
                'old ordered definition conclusions changed')
    _same_terms(old['REWRITE'], current['REWRITE'], 'old ordered rewrite conclusions changed')
    require(all(after['types'].get(name) == arity for name, arity in before['type_rows']),
            'old type registry membership changed')
    require(all(after['constants'].get(name) == ty for name, ty in before['constant_rows']),
            'old constant registry membership changed')
    new_types = [(name, arity) for name, arity in after['type_rows'] if name not in before['types']]
    new_constants = [(name, ty) for name, ty in after['constant_rows'] if name not in before['constants']]
    require(len(new_types) == 3 and set(new_types) == {
        (row['name'], row['arity']) for row in contract['expected_new_types']}, 'unexpected full-state type delta')
    new_definitions = current['DEFINITION'][:definition_delta]
    require(all(row['free_variables'] == 0 for row in new_definitions), 'nonclosed new definition')
    records, other_lines = _protocol_records(log_text)
    position = 0

    def take(label):
        nonlocal position
        require(position < len(records) and records[position][0] == label,
                'missing, duplicated or reordered stage2 record: ' + label)
        values = records[position][1]
        position += 1
        return values

    def indexed(label, index, types, constants, free=None):
        actual, encoded = take(label)
        require(actual == str(index), 'wrong stage2 record index: ' + label)
        return _term(encoded, types, constants, free)

    def named(label, name, free=None):
        actual, encoded = take(label)
        require(actual == name, 'wrong stage2 record name: ' + label)
        return _term(encoded, after['types'], after['constants'], free)

    before_axioms = []
    for i, term in enumerate(old['AXIOM']):
        observed = indexed('BEFORE AXIOM', i, before['types'], before['constants'], 0)
        _same(term, observed, 'before axiom differs from supplied baseline')
        before_axioms.append({'index': i, **_public_term(observed)})
    prestate = tuple(natural(v) for v in take('PRESTATE PASS'))
    require(prestate == (len(old['DEFINITION']), len(old['REWRITE']), len(before['types']), len(before['constants'])),
            'prestate marker does not describe complete supplied baseline')
    exports = []
    for row in contract['exact_export_quotations']:
        expected = named('EXPECTED', row['name'], 0)
        actual = named('EXPORT', row['name'], 0)
        _same(expected, actual, 'export expected/actual terms are not alpha-equivalent')
        exports.append({'name': row['name'], 'source_quotation': row['quotation'],
                        'source_quotation_sha256': row['quotation_sha256'],
                        'expected': _public_term(expected), 'actual': _public_term(actual)})
    declarations = []
    declaration_terms = {}
    for row in contract['exact_declaration_quotations']:
        name = row['unit'] + '.' + row['name']
        free = 0 if row['expected_term_operation'] == 'universal_close_free_variables' else None
        expected = named('DECLARATION EXPECTED', name, free)
        actual = named('DECLARATION ACTUAL', name, free)
        _same(expected, actual, 'declaration expected/actual terms are not alpha-equivalent')
        declaration_terms[name] = actual
        declarations.append({'name': name, 'source_quotation': row['quotation'],
                             'expected_term_operation': row['expected_term_operation'],
                             'expected': _public_term(expected), 'actual': _public_term(actual)})
    witnesses = []
    for name in contract['registration_witnesses']:
        term = named('REGISTRATION WITNESS', name)
        if name in declaration_terms:
            _same(term, declaration_terms[name], 'declaration and its registration witness differ')
        witnesses.append({'name': name, **_public_term(term)})
    after_axioms = []
    for i, term in enumerate(current['AXIOM']):
        observed = indexed('AFTER AXIOM', i, after['types'], after['constants'], 0)
        _same(term, observed, 'after axiom differs from supplied terminal state')
        after_axioms.append({'index': i, **_public_term(observed)})
    definitions = []
    for i, term in enumerate(new_definitions):
        observed = indexed('NEW DEFINITION', i, after['types'], after['constants'], 0)
        _same(term, observed, 'new definition record differs from complete state delta')
        definitions.append({'index': i, **_public_term(observed)})
    type_records = []
    for i, pair in enumerate(new_types):
        index, encoded, arity = take('NEW TYPE')
        require(index == str(i), 'wrong new type index')
        name = unhex(encoded).decode('utf-8')
        require((name, natural(arity)) == pair, 'new type record differs from complete state delta/order')
        type_records.append({'index': i, 'name': name, 'name_hex': encoded, 'arity': natural(arity)})
    constant_records = []
    for i, pair in enumerate(new_constants):
        index, encoded = take('NEW CONSTANT')
        require(index == str(i), 'wrong new constant index')
        raw = unhex(encoded)
        parser = Decoder(raw, after['types'])
        name = parser.atom()
        ty = parser.ty()
        parser.finish()
        require((name, ty) == pair, 'new constant record differs from complete state delta/order')
        constant_records.append({'index': i, 'name': name, 'atom_and_type_hex': encoded, 'sha256': _sha(raw)})
    delta = tuple(natural(v) for v in take('STATE DELTA'))
    require(delta == (len(old['DEFINITION']), len(current['DEFINITION']), definition_delta,
                      len(new_constants), len(new_types)), 'delta marker differs from complete actual supplied state delta')
    take('EXPORT AUDIT PASS')
    require(position == len(records), 'unconsumed trailing stage2 protocol record')
    return {
        'status': 'supplied_stage2_log_and_fullstate_consistent_pending_independent_review',
        'encoding': 'native_export_term-v1', 'contract_sha256': CONTRACT_SHA256,
        'protocol_labels': list(PROTOCOL_LABELS), 'protocol_row_count': len(records),
        'non_stage2_log_lines_outside_this_consumer': other_lines,
        'all_protocol_rows_consumed_once_in_exact_order': True,
        'before_axioms': before_axioms, 'after_axioms': after_axioms,
        'prestate_counts_observed_in_supplied_state': dict(zip(('definitions', 'rewrites', 'types', 'constants'), prestate)),
        'exports': exports, 'declarations': declarations, 'registration_witnesses': witnesses,
        'new_definition_conclusions': definitions, 'new_types': type_records,
        'new_constant_atom_and_type_encodings': constant_records,
        'actual_delta_observed_in_supplied_state': {'definitions': definition_delta,
                                                   'constants': len(new_constants), 'types': len(new_types)},
        'old_ordered_definitions_rewrites_axioms_and_registry_membership_preserved': True,
        'baseline_state_input_sha256': _sha(json.dumps(baseline_state, sort_keys=True, separators=(',', ':')).encode()),
        'terminal_state_input_sha256': _sha(json.dumps(terminal_state, sort_keys=True, separators=(',', ':')).encode()),
        'hypothesis_evidence': 'Full-state theorem rows require zero hypotheses. The retained producer checks export/declaration/witness hypotheses, but does not serialize them.',
        'independent_quotation_elaboration_and_registration_delta_review_pending': True,
        'source_quotation_binding': 'Frozen original quotation text and closure operation retained; expected/actual structural equality alone does not independently authenticate quotation elaboration.',
        'caller_authentication_required': ['accepted Linux342 origin and complete full-state provenance',
                                           'exact source/object/provider bytes',
                                           'complete baseline registry and its exact 35-unit extension',
                                           'process admission, child exit, parent success boundary and cleanup'],
        'actual_acceptance_anchors': {'Linux342_origin': None, 'Linux_stage2_acceptance': None,
                                     'registry': None, 'process_lineage': None, 'output_identities': None},
        'accepted': False, 'full_port_complete': False,
    }
