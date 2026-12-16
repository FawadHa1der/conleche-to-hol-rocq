"""Static prelude source and declaration checks. No compiler or HOL process."""
import hashlib
import json
import re
import unittest

from check_hol_stage2_delta import number
import hol_knot_prelude as p
from hol_stage2_inductives import _fun, _type
from hol_stage2_linux_audit_v1 import BOOL, Decoder, _alpha, _term
from test_hol_knot_next_types import encode


def table_from_ml(ml):
    """Recover byte boundaries independently of the upstream file parser."""
    rows = re.findall(rb'^  \[([\d;]+)\]', ml, re.M)
    return b''.join(bytes(map(int, row.split(b';'))) + b'\n' for row in rows)


def states(payload):
    a, b = ('var', 'A'), ('var', 'B')
    la, lb = _type('list', a), _type('list', b)
    types = dict(bool=0, num=0, list=1, fun=2)
    constants = {'=': _fun(a, a, BOOL), 'NIL': la, 'CONS': _fun(a, la, la),
                 'MAP': _fun(_fun(a, b), la, lb), 'APPEND': _fun(la, la, la),
                 '_0': p.NUM, **{n: _fun(p.NUM, p.NUM) for n in ('BIT0', 'BIT1', 'NUMERAL')}}
    terms = dict(DEFINITION=[], REWRITE=[], AXIOM=[])
    old = dict(types=types, constants=constants, type_rows=list(types.items()),
               constant_rows=list(constants.items()), terms=terms)
    constants = {p.CHUNKS: p.TABLE, p.LINES: p.TABLE, **constants}
    lines, chunks = p.equations(payload)
    # Use the native decoder directly on the binary term to avoid converting
    # 11 million characters from hex after having just serialized its bytes.
    content = p.serialize(lines)
    reader = Decoder(content, types, constants)
    ty, variables, tree = reader.term()
    reader.finish()
    if ty != BOOL or variables:
        raise AssertionError('not a closed proposition')
    line = dict(hex=content.hex(), alpha=_alpha(tree), free_variables=0,
                sha256=hashlib.sha256(content).hexdigest())
    chunk = _term(encode(chunks).encode().hex(), types, constants, 0)
    terms = dict(terms, DEFINITION=[chunk, line])
    new = dict(old, constants=constants, constant_rows=list(constants.items()), terms=terms)
    named = {p.LINE_THM: line['hex'], p.CHUNK_THM: chunk['hex']}
    return old, new, named


class Prelude(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ml = p.SOURCE.read_bytes()
        cls.payload = table_from_ml(cls.ml)
        cls.old, cls.new, cls.named = states(cls.payload)
        cls.defs = cls.new['terms']['DEFINITION']

    def test_original_ml_and_byte_boundaries(self):
        bindings = p.source_bindings(self.ml, self.payload)
        self.assertEqual([r['name'] for r in bindings], [p.LINE_THM, p.CHUNK_THM])
        self.assertEqual(len(p.split(self.payload)), 253)
        self.assertEqual(len(self.payload), 15700)
        self.assertIn(b'\xce\xb1', self.payload)
        self.assertEqual([len(row) for row in p.split(self.payload)][-1], 632)

    @unittest.skipUnless(p.PIN.is_file(), 'upstream checkout unavailable')
    def test_upstream_and_preview(self):
        self.assertEqual(self.payload, p.PIN.read_bytes())
        plan = p.preview()
        self.assertEqual(plan['row'], 1368)
        self.assertEqual(plan['lines_equation_bytes'], 5630365)
        self.assertFalse(plan['proof_acceptance'] or plan['full_port_complete'])

    def test_wrong_byte_changed_delimiter_and_changed_generator(self):
        for data in (self.payload.replace(b'\xce\xb1', b'\xce\xb2', 1), self.payload[:-1],
                     self.payload.replace(b'\n', b' ', 1)):
            with self.assertRaisesRegex(ValueError, 'upstream prelude'):
                p.equations(data)
        for before, after in [(b'Array.init 256', b'Array.init 255'), (b'APPEND l [10]', b'APPEND l [11]'),
                              (b'123;34', b'122;34')]:
            with self.assertRaisesRegex(ValueError, 'generated ML'):
                p.source_bindings(self.ml.replace(before, after, 1), self.payload)

    def test_all_byte_numerals_and_serialization(self):
        for n in range(256):
            term = p.numeral(n)
            self.assertEqual(number(term), n)
            self.assertEqual(p.serialize(term), encode(term).encode())
        self.assertEqual(p.numeral(0)[2], ('c', '_0', p.NUM))
        for n in (-1, 256, True):
            with self.assertRaisesRegex(ValueError, 'one byte'):
                p.numeral(n)
        self.assertEqual(self.defs[1]['sha256'],
                         '1af612ff27a40681a1e7fddaaf1b2fdd524d3235345a36fd0b4ca59f21535191')

    def test_observer_and_complete_delta(self):
        generated, quoted = self.named.values()
        events = [['HBYTES_GENERATED', p.LINE_THM, '0', '0', generated],
                  ['HBYTES_QUOTED', p.CHUNK_THM, '0', '0', quoted, quoted]]
        source = p.observer().decode()
        self.assertIn('parse_term ' + json.dumps(p.QUOTE), source)
        self.assertIn('check ' + p.LINE_THM, source)
        self.assertNotIn('@@', source)
        named = p.observations(self.new, events)
        report = p.check_delta(self.old, self.new, named, self.payload)
        self.assertEqual(report['lines_equation_sha256'], self.defs[1]['sha256'])
        self.assertFalse(report['proof_acceptance'] or report['full_port_complete'])
        events[0][2] = '1'
        with self.assertRaisesRegex(ValueError, 'wrong prelude events'):
            p.observations(self.new, events)
        events[0][2] = '0'
        events[1][4] = quoted.replace(b'BIT1'.hex(), b'BIT0'.hex(), 1)
        with self.assertRaisesRegex(ValueError, 'independently parsed'):
            p.observations(self.new, events)

    def test_changed_line_primitive_and_named_bytes(self):
        chunk, line = self.defs
        modified = line['hex'].replace(b'BIT1'.hex(), b'BIT0'.hex(), 1)
        self.assertNotEqual(modified, line['hex'])
        named = {**self.named, p.LINE_THM: modified}
        for actual, raw in [(line, named), (dict(line, hex=modified), self.named),
                            (dict(line, hex=modified), named)]:
            with self.assertRaisesRegex(ValueError, 'line equation'):
                p.check_declarations(self.new, [chunk, actual], raw, self.payload)
        # Even matching raw metadata cannot cover a changed decoded tree.
        changed = dict(line, alpha=(*line['alpha'][:2], ('c', 'NIL', p.TABLE)))
        with self.assertRaisesRegex(ValueError, 'line application'):
            p.check_declarations(self.new, [chunk, changed], self.named, self.payload)

    def test_noncanonical_numeral_and_hidden_binding(self):
        # A leading zero bit preserves numerical value but changes the
        # conservative primitive definition. Reject this exact-body change.
        first = p.numeral(123)
        alternate = p.serialize(first).replace(p.serialize(('c', '_0', p.NUM)),
                                               p.serialize(('a', ('c', 'BIT0', _fun(p.NUM, p.NUM)),
                                                            ('c', '_0', p.NUM))))
        parser = Decoder(alternate, self.new['types'], self.new['constants'])
        _, free, tree = parser.term()
        parser.finish()
        self.assertFalse(free)
        self.assertEqual(number(tree), 123)
        changed = self.named[p.LINE_THM].replace(p.serialize(first).hex(), alternate.hex(), 1)
        with self.assertRaisesRegex(ValueError, 'line equation'):
            p.check_declarations(self.new, self.defs, {**self.named, p.LINE_THM: changed}, self.payload)
        hidden = {**self.named, 'Other.HIDDEN': self.named[p.CHUNK_THM]}
        with self.assertRaisesRegex(ValueError, 'sequence'):
            p.check_declarations(self.new, self.defs, hidden, self.payload)

    def test_alpha_rename_and_changed_newline(self):
        chunk, line = self.defs
        rename = chunk['hex'].replace(b'v1:l'.hex(), b'v1:z'.hex())
        self.assertNotEqual(rename, chunk['hex'])
        p.check_declarations(self.new, self.defs, {**self.named, p.CHUNK_THM: rename}, self.payload)
        wrong = chunk['hex'].replace(b'BIT0'.hex(), b'BIT1'.hex(), 1)
        decoded = _term(wrong, self.new['types'], self.new['constants'], 0)
        with self.assertRaisesRegex(ValueError, 'chunk equation'):
            p.check_declarations(self.new, [decoded, line], {**self.named, p.CHUNK_THM: wrong}, self.payload)

    def test_wrong_types_order_or_prior_state(self):
        new = self.new
        wrong = dict(new, constants={**new['constants'], 'CONS': _fun(BOOL, p.LINE, p.LINE)})
        with self.assertRaisesRegex(ValueError, 'registered constant type'):
            p.check_declarations(wrong, self.defs, self.named, self.payload)
        wrong = dict(new, constant_rows=new['constant_rows'][:2][::-1] + new['constant_rows'][2:])
        with self.assertRaisesRegex(ValueError, 'constant registration'):
            p.check_delta(self.old, wrong, self.named, self.payload)
        wrong = dict(new, terms=dict(new['terms'], AXIOM=[self.defs[0]]))
        with self.assertRaisesRegex(ValueError, 'changed AXIOM'):
            p.check_delta(self.old, wrong, self.named, self.payload)
        with self.assertRaisesRegex(ValueError, 'line equation'):
            p.check_declarations(new, self.defs[::-1], self.named, self.payload)


if __name__ == '__main__':
    unittest.main()
