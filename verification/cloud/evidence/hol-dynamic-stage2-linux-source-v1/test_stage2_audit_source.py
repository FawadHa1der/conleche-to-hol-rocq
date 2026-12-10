"""Pure synthetic string/AST regressions; no HOL, provider or process evidence.

Only the new pure consumer source and frozen source-design JSON are opened.
The realistic record names/cardinalities surround deliberately synthetic terms;
a passing fixture must still report accepted=False and null actual anchors.
"""

import ast
import copy
import json
from pathlib import Path
import unittest


CLOUD = Path(__file__).resolve().parents[2]
SOURCE = CLOUD / 'hol_stage2_linux_audit_v1.py'
CONTRACT = CLOUD / 'evidence/hol-dynamic-stage2-linux-source-design-v1/exact-audit-contract.json'
tree = ast.parse(SOURCE.read_text())
for statement in tree.body:
    if isinstance(statement, ast.Import):
        assert {alias.name for alias in statement.names} <= {'hashlib', 'json', 're'}
    else:
        assert isinstance(statement, (ast.Expr, ast.Assign, ast.FunctionDef, ast.ClassDef))
scope = {'__name__': '__stage2_pure_source_fixture__'}
exec(compile(tree, str(SOURCE), 'exec'), scope)
AUDIT = scope['audit_log']
RAW_CONTRACT = CONTRACT.read_bytes()
DATA = scope['contract_from_bytes'](RAW_CONTRACT)


def atom(name):
    return str(len(name.encode())) + ':' + name


def ty(name, *arguments):
    return 't' + atom(name) + '[' + ''.join(arguments) + ']'


BOOL = ty('bool')
FUN = lambda left, right: ty('fun', left, right)
TVAR = 'v' + atom('A')
FORALL_SCHEMA = FUN(FUN(TVAR, BOOL), BOOL)
FORALL_BOOL = FUN(FUN(BOOL, BOOL), BOOL)


def const(name, value_type=BOOL):
    return 'c' + atom(name) + value_type


def variable(name, value_type=BOOL):
    return 'v' + atom(name) + value_type


def apply(left, right):
    return 'a(' + left + ')(' + right + ')'


def abstract(name, body):
    return 'l(' + variable(name) + ')(' + body + ')'


def forall(name):
    return apply(const('!', FORALL_BOOL), abstract(name, variable(name)))


def hx(value):
    return value.encode().hex()


def state(types, constants, axioms, definitions, rewrites):
    terms = []
    for kind, items in [('AXIOM', axioms), ('DEFINITION', definitions), ('REWRITE', rewrites)]:
        terms += [[kind, str(i), '0', '0', hx(value)] for i, value in enumerate(items)]
    return {'TYPE': [[str(i), hx(name), str(arity)] for i, (name, arity) in enumerate(types)],
            'CONSTANT': [[str(i), hx(name), hx(value_type)] for i, (name, value_type) in enumerate(constants)],
            'TERM': terms}


def fixture():
    types = [('bool', 0), ('fun', 2)]
    names = ['T', 'F', 'A0', 'A1', 'A2', 'D0', 'D1', 'R0', 'R1']
    constants = [(name, BOOL) for name in names] + [('!', FORALL_SCHEMA)]
    additions = [('N' + str(i), BOOL) for i in range(18)]
    axioms = [const('A' + str(i)) for i in range(3)]
    old_definitions = [const('D0'), const('D1')]
    rewrites = [const('R0'), const('R1')]
    new_types = [(row['name'], row['arity']) for row in DATA['expected_new_types']]
    new_definitions = [const(name) for name, _ in additions]
    baseline = state(types, constants, axioms, old_definitions, rewrites)
    terminal = state(new_types + types, additions + constants, axioms,
                     new_definitions + old_definitions, rewrites)
    lines = []

    def emit(label, payload):
        lines.append('[DYNAMIC RESTORE STAGE2 ' + label + '] ' + payload)

    for i, term in enumerate(axioms):
        emit('BEFORE AXIOM', str(i) + ' ' + hx(term))
    emit('PRESTATE PASS', 'source_axioms=3 definitions=2 rewrites=2 types=2 constants=10')
    for row in DATA['exact_export_quotations']:
        for label in ('EXPECTED', 'EXPORT'):
            emit(label, row['name'] + ' ' + hx(const('T')))
    for row in DATA['exact_declaration_quotations']:
        name = row['unit'] + '.' + row['name']
        for label in ('DECLARATION EXPECTED', 'DECLARATION ACTUAL'):
            emit(label, name + ' ' + hx(const('T')))
    for name in DATA['registration_witnesses']:
        emit('REGISTRATION WITNESS', name + ' ' + hx(const('T')))
    for i, term in enumerate(axioms):
        emit('AFTER AXIOM', str(i) + ' ' + hx(term))
    for i, term in enumerate(new_definitions):
        emit('NEW DEFINITION', str(i) + ' ' + hx(term))
    for i, (name, arity) in enumerate(new_types):
        emit('NEW TYPE', str(i) + ' ' + hx(name) + ' ' + str(arity))
    for i, (name, value_type) in enumerate(additions):
        emit('NEW CONSTANT', str(i) + ' ' + hx(atom(name) + value_type))
    emit('STATE DELTA', 'definitions_before=2 definitions_after=20 new_definitions=18 new_constants=18 new_types=3 declaration_pairs=37 registration_witnesses=46 independent_delta_review_pending=true')
    emit('EXPORT AUDIT PASS', 'closed_exports=146 exactly_three_source_axioms=true state_delta_recorded=true')
    return '\n'.join(lines) + '\n', baseline, terminal


def replace_record(text, label, identifier, payload):
    prefix = '[DYNAMIC RESTORE STAGE2 ' + label + '] ' + identifier + ' '
    lines = text.splitlines()
    matches = [i for i, line in enumerate(lines) if line.startswith(prefix)]
    assert len(matches) == 1
    lines[matches[0]] = prefix + payload
    return '\n'.join(lines) + '\n'


class PureStage2ConsumerTests(unittest.TestCase):
    def setUp(self):
        self.log, self.before, self.after = fixture()

    def audit(self, text=None, before=None, after=None):
        return AUDIT(self.log if text is None else text, RAW_CONTRACT,
                     self.before if before is None else before,
                     self.after if after is None else after)

    def rejected(self, text=None, before=None, after=None):
        with self.assertRaises(ValueError):
            self.audit(text, before, after)

    def test_complete_synthetic_fixture_is_consistency_only(self):
        result = self.audit()
        self.assertEqual(len(result['exports']), 146)
        self.assertEqual(len(result['declarations']), 37)
        self.assertEqual(len(result['registration_witnesses']), 46)
        self.assertEqual(len(result['protocol_labels']), 13)
        self.assertEqual(result['protocol_row_count'], 460)
        self.assertEqual(result['actual_delta_observed_in_supplied_state'], {'definitions': 18, 'constants': 18, 'types': 3})
        self.assertFalse(result['accepted'])
        self.assertFalse(result['full_port_complete'])
        self.assertTrue(all(value is None for value in result['actual_acceptance_anchors'].values()))
        self.assertTrue(result['independent_quotation_elaboration_and_registration_delta_review_pending'])
        self.assertEqual(result['prestate_counts_observed_in_supplied_state']['definitions'], 2)

    def test_contract_bytes_are_pinned(self):
        with self.assertRaises(ValueError):
            AUDIT(self.log, RAW_CONTRACT + b' ', self.before, self.after)

    def test_every_record_missing_or_duplicate_rejects(self):
        lines = self.log.splitlines(keepends=True)
        for index in range(len(lines)):
            with self.subTest(index=index, mutation='missing'):
                self.rejected(''.join(lines[:index] + lines[index + 1:]))
            with self.subTest(index=index, mutation='duplicate'):
                self.rejected(''.join(lines[:index] + [lines[index]] + lines[index:]))

    def test_every_adjacent_protocol_record_swap_rejects(self):
        lines = self.log.splitlines(keepends=True)
        for index in range(len(lines) - 1):
            changed = lines[:]
            changed[index], changed[index + 1] = changed[index + 1], changed[index]
            with self.subTest(index=index):
                self.rejected(''.join(changed))

    def test_unknown_misplaced_and_trailing_protocol_data(self):
        for bad in (
            '[DYNAMIC RESTORE STAGE2 UNKNOWN] x\n',
            'prefix [DYNAMIC RESTORE STAGE2 BEFORE AXIOM] 0 aa\n',
            '[DYNAMIC RESTORE STAGE2 BEFORE AXIOM] 00 aa\n',
            '[DYNAMIC RESTORE STAGE2 BEFORE AXIOM] 0 AA\n',
            '[DYNAMIC RESTORE STAGE2 BEFORE AXIOM] 0 a\n',
            '[DYNAMIC RESTORE STAGE2 BEFORE AXIOM] 0 aa trailing\n',
            '[DYNAMIC RESTORE STAGE2 BAD\n',
            'DYNAMIC RESTORE STAGE2 malformed\n',
        ):
            with self.subTest(bad=bad):
                self.rejected(self.log + bad)

    def test_log_framing_and_failure_markers(self):
        for text in (self.log[:-1], self.log + '\r\n', self.log + '\x00\n', '',
                     self.log + 'Fatal error: x\n', self.log + 'Exception: x\n',
                     self.log + 'Error in included file\n', self.log + 'DYNAMIC RESTORE STAGE2: failure\n'):
            with self.subTest(last=text[-40:]):
                self.rejected(text)

    def test_surrounding_log_is_explicitly_outside_consumer(self):
        result = self.audit('ordinary diagnostic\n' + self.log + '[NATIVE OTHER CONTROL]\n')
        self.assertEqual(result['non_stage2_log_lines_outside_this_consumer'], 2)
        self.assertFalse(result['accepted'])

    def test_all_prestate_counts_and_delta_counts_bound_to_fullstate(self):
        replacements = [
            ('source_axioms=3', 'source_axioms=4'), ('definitions=2', 'definitions=3'),
            ('rewrites=2', 'rewrites=3'), ('types=2', 'types=3'), ('constants=10', 'constants=11'),
            ('definitions_before=2', 'definitions_before=3'), ('definitions_after=20', 'definitions_after=21'),
            ('new_definitions=18', 'new_definitions=19'), ('new_constants=18', 'new_constants=19'),
            ('new_types=3', 'new_types=4'), ('declaration_pairs=37', 'declaration_pairs=38'),
            ('registration_witnesses=46', 'registration_witnesses=47'), ('closed_exports=146', 'closed_exports=147'),
            ('independent_delta_review_pending=true', 'independent_delta_review_pending=false'),
            ('definitions_before=2', 'definitions_before=02'),
        ]
        for old, new in replacements:
            with self.subTest(old=old):
                self.rejected(self.log.replace(old, new))

    def test_wrong_export_declaration_witness_names(self):
        for label, name in [
            ('EXPECTED', DATA['exact_export_quotations'][0]['name']),
            ('EXPORT', DATA['exact_export_quotations'][0]['name']),
            ('DECLARATION EXPECTED', DATA['registration_witnesses'][0]),
            ('DECLARATION ACTUAL', DATA['registration_witnesses'][0]),
            ('REGISTRATION WITNESS', DATA['registration_witnesses'][0]),
        ]:
            marker = '[DYNAMIC RESTORE STAGE2 ' + label + '] ' + name
            with self.subTest(label=label):
                self.rejected(self.log.replace(marker, marker + '_WRONG'))

    def test_term_pairs_and_shared_witness_agree(self):
        for label, name in [
            ('EXPORT', DATA['exact_export_quotations'][0]['name']),
            ('DECLARATION ACTUAL', DATA['registration_witnesses'][0]),
            ('REGISTRATION WITNESS', DATA['registration_witnesses'][0]),
        ]:
            with self.subTest(label=label):
                self.rejected(replace_record(self.log, label, name, hx(const('F'))))

    def test_alpha_equivalence_and_polymorphic_constant_instance(self):
        name = DATA['exact_export_quotations'][0]['name']
        text = replace_record(self.log, 'EXPECTED', name, hx(forall('x')))
        text = replace_record(text, 'EXPORT', name, hx(forall('renamed')))
        self.assertFalse(self.audit(text)['accepted'])

    def test_capture_is_not_alpha_equivalence(self):
        name = DATA['exact_export_quotations'][0]['name']
        text = replace_record(self.log, 'EXPECTED', name, hx(forall('x')))
        captured = apply(const('!', FORALL_BOOL), abstract('renamed', variable('x')))
        text = replace_record(text, 'EXPORT', name, hx(captured))
        self.rejected(text)

    def test_closed_exports_and_universally_closed_declarations(self):
        for label, name in [('EXPECTED', DATA['exact_export_quotations'][0]['name']),
                            ('DECLARATION EXPECTED', DATA['registration_witnesses'][0])]:
            with self.subTest(label=label):
                self.rejected(replace_record(self.log, label, name, hx(variable('free'))))

    def test_auxiliary_witnesses_do_not_invent_free_variable_closure(self):
        name = 'Source_cached_control.source_mode_memos_INDUCT'
        text = replace_record(self.log, 'REGISTRATION WITNESS', name, hx(variable('free')))
        result = self.audit(text)
        witness = next(row for row in result['registration_witnesses'] if row['name'] == name)
        self.assertEqual(witness['free_variables'], 1)
        self.assertFalse(result['accepted'])

    def test_strict_type_and_term_grammar(self):
        name = DATA['exact_export_quotations'][0]['name']
        malformed = [
            '', 'x', 'c01:T' + BOOL, 'c2:T' + BOOL, const('unknown'), const('T', ty('unknown')),
            const('T', ty('bool', BOOL)), const('T') + 'junk', apply(const('T'), const('T')),
            'l(' + const('T') + ')(' + const('T') + ')', 'v1:x' + BOOL,
            const('T', TVAR), const('!', FUN(BOOL, BOOL)),
            apply(const('!', FORALL_BOOL), abstract('x', variable('x'))) + ')',
        ]
        for term in malformed:
            with self.subTest(term=term):
                self.rejected(replace_record(self.log, 'EXPECTED', name, hx(term)))

    def test_ordered_old_theorem_state_and_axioms_preserved(self):
        for kind in ('AXIOM', 'DEFINITION', 'REWRITE'):
            changed = copy.deepcopy(self.after)
            selected = [row for row in changed['TERM'] if row[0] == kind]
            left, right = selected[-2:]
            left[-1], right[-1] = right[-1], left[-1]
            with self.subTest(kind=kind):
                self.rejected(after=changed)

    def test_fullstate_duplicate_and_malformed_indices(self):
        for key in ('TYPE', 'CONSTANT', 'TERM'):
            changed = copy.deepcopy(self.after)
            changed[key].append(changed[key][-1][:])
            with self.subTest(key=key, mutation='duplicate'):
                self.rejected(after=changed)
            changed = copy.deepcopy(self.after)
            changed[key][0][0 if key != 'TERM' else 1] = '00'
            with self.subTest(key=key, mutation='index'):
                self.rejected(after=changed)

    def test_fullstate_shape_keys_kind_hypotheses_and_freecounts(self):
        for key, value in [('extra', []), ('TYPE', ())]:
            changed = copy.deepcopy(self.after)
            changed[key] = value
            self.rejected(after=changed)
        for position, value in [(0, 'UNKNOWN'), (2, '1'), (2, '00'), (3, '1'), (3, '-1'), (4, hx(const('T') + 'x'))]:
            changed = copy.deepcopy(self.after)
            changed['TERM'][0][position] = value
            with self.subTest(position=position, value=value):
                self.rejected(after=changed)

    def test_fullstate_term_phase_order(self):
        changed = copy.deepcopy(self.after)
        changed['TERM'] = changed['TERM'][3:] + changed['TERM'][:3]
        self.rejected(after=changed)

    def test_complete_new_definition_delta(self):
        self.rejected(replace_record(self.log, 'NEW DEFINITION', '0', hx(const('F'))))
        changed = copy.deepcopy(self.after)
        new_definition = next(row for row in changed['TERM'] if row[0] == 'DEFINITION')
        new_definition[3:] = ['1', hx(variable('free'))]
        self.rejected(after=changed)

    def test_no_guessed_definition_delta_above_lower_bound(self):
        changed = copy.deepcopy(self.after)
        old_last = next(i for i, row in enumerate(changed['TERM']) if row[0] == 'DEFINITION' and row[1] == '18')
        changed['TERM'].insert(old_last, ['DEFINITION', '18', '0', '0', hx(const('T'))])
        for i, row in enumerate(row for row in changed['TERM'] if row[0] == 'DEFINITION'):
            row[1] = str(i)
        text = self.log.replace('[DYNAMIC RESTORE STAGE2 NEW TYPE] 0 ',
                                '[DYNAMIC RESTORE STAGE2 NEW DEFINITION] 18 ' + hx(const('T')) + '\n[DYNAMIC RESTORE STAGE2 NEW TYPE] 0 ')
        text = text.replace('definitions_after=20 new_definitions=18', 'definitions_after=21 new_definitions=19')
        self.assertEqual(self.audit(text, after=changed)['actual_delta_observed_in_supplied_state']['definitions'], 19)

    def test_registry_membership_types_and_actual_new_type_order(self):
        changed = copy.deepcopy(self.after)
        changed['TYPE'][0][1] = hx('unexpected_type')
        self.rejected(after=changed)
        changed = copy.deepcopy(self.after)
        changed['TYPE'][0][2] = '1'
        self.rejected(after=changed)
        changed = copy.deepcopy(self.after)
        changed['TYPE'].append([str(len(changed['TYPE'])), hx('extra_type'), '0'])
        self.rejected(after=changed)
        first, second = DATA['expected_new_types'][:2]
        text = replace_record(self.log, 'NEW TYPE', '0', hx(second['name']) + ' 0')
        text = replace_record(text, 'NEW TYPE', '1', hx(first['name']) + ' 0')
        self.rejected(text)

    def test_complete_constant_delta_and_membership(self):
        for value in (atom('N1') + BOOL, atom('N0') + TVAR, atom('N0') + BOOL + 'x'):
            self.rejected(replace_record(self.log, 'NEW CONSTANT', '0', hx(value)))
        changed = copy.deepcopy(self.after)
        changed['CONSTANT'].append([str(len(changed['CONSTANT'])), hx('unlisted'), hx(BOOL)])
        self.rejected(after=changed)
        changed = copy.deepcopy(self.after)
        changed['CONSTANT'][-1][2] = hx(BOOL)
        self.rejected(after=changed)


if __name__ == '__main__':
    unittest.main()
