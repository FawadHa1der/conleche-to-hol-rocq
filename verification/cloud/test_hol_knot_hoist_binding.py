"""Adverse source and typed fixtures. No HOL invocations or proof credit."""
from copy import deepcopy
import re
import unittest

import hol_knot_hoist_binding as h
from hol_stage2_inductives import BOOL, _app, _eq, _fun, _type
from hol_knot_prelude import serialize
from hol_stage2_linux_audit_v1 import _term


def fixture():
    a = ('var', 'A')
    types = dict(bool=0, list=1, prod=2, option=1, fun=2, num=0, kname=0,
                 kdeclaration=0, constant_info=0)
    env = ('c', h.OLD, h.ENV)
    # The unrelated earlier definition is opaque in this fixture. Its real
    # right hand side is authenticated by the preceding state, never inferred.
    before = {'=': _fun(a, a, BOOL), '!': _fun(_fun(a, BOOL), BOOL),
              'NIL': _type('list', a), '_0': h.NUM, 'NUMERAL': _fun(h.NUM, h.NUM),
              h.OLD: h.ENV, 'guiding_function': h.ENV}
    opaque = _eq(h.ENV, env, ('c', 'guiding_function', h.ENV))
    old_def = _term(serialize(opaque).hex(), types, before, 0)
    old = dict(types=types, constants=before, terms=dict(DEFINITION=[old_def]))
    after = {**before, h.FROM: _fun(h.DECLS, h.NUM, h.INDEX, h.INDEX), h.NEW: h.HOIST}
    named, primitive = h.equations()
    new_def = _term(serialize(primitive).hex(), types, after, 0)
    new = dict(types=types, constants=after, terms=dict(DEFINITION=[new_def, deepcopy(old_def)]))
    return old, new, {h.DECL: serialize(named).hex()}


class Hoist(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = h.order.root({})['ordered_units']

    def data(self, i):
        row = self.rows[i-1]
        return row, h.src.local(row['host_source']).read_bytes()

    def test_full_inventory(self):
        preview = h.preview()
        self.assertEqual(preview['raw_occurrences'], {74: 4, 77: 3, 1364: 4, 1366: 3})
        self.assertEqual(set(preview['changed_quotations']), h.USES)
        self.assertFalse(preview['proof_acceptance'] or preview['full_port_complete'])

    def test_identity(self):
        for i in [74, 77, 1365]:
            row, data = self.data(i)
            self.assertEqual(h.stage(i, data), data)
            exp, dec, _ = h.src.bindings(row, *h.src.source_text(data, row['unit']))
            for group in [exp, dec]:
                self.assertEqual(h.bindings(i, group), group)

    def test_spans(self):
        # An independent per-line replacement checks the exact seven sites.
        for i, nums in [(1364, [17, 24, 69, 75]), (1366, [10, 27, 37])]:
            _, data = self.data(i)
            lines = data.splitlines(keepends=True)
            for n in nums:
                lines[n-1], count = re.subn(rb'\bsource_indexBuild\b', b'source_hoistIndexBuild', lines[n-1])
                self.assertEqual(count, 1)
            self.assertEqual(h.stage(i, data), b''.join(lines))
            self.assertEqual(h.rewrite(i, b''.join(lines), True), data)

    def test_longer_names(self):
        text = "source_indexBuildFrom source_indexBuild' xsource_indexBuild _source_indexBuild"
        self.assertEqual(h.substitute(text, h.OLD, h.NEW), text)

    def test_cross_file_and_drift(self):
        _, data = self.data(1364)
        with self.assertRaises(ValueError):
            h.stage(1366, data)
        with self.assertRaises(ValueError):
            h.stage(1364, data + b' ')
        with self.assertRaises(ValueError):
            h.rewrite(1364, h.stage(1364, data).replace(h.NEW.encode(), h.OLD.encode(), 1), True)

    def test_mismatched_binding(self):
        row, data = self.data(1364)
        _, dec, _ = h.src.bindings(row, *h.src.source_text(data, row['unit']))
        index, = [r for r in dec if r['name'] == h.DECL]
        for changes in [dict(head=h.NEW), dict(quotation='T'), dict(kind='prove'),
                        dict(local_name='OTHER'), dict(unit='Source_indexed_env')]:
            with self.assertRaises(ValueError):
                h.bindings(1364, [dict(index, **changes)])

    def test_equations(self):
        before, after, declarations = fixture()
        result = h.check_kernel(before, after, declarations)
        self.assertEqual(result['new_head'], h.NEW)
        self.assertNotEqual(result['primitive_sha256'], result['named_sha256'])

    def test_type_collision(self):
        for key, replacement in [(h.NEW, h.ENV), (h.OLD, h.HOIST), (h.FROM, h.HOIST)]:
            old, new, named = fixture()
            new['constants'][key] = replacement
            with self.assertRaises(ValueError):
                h.check_kernel(old, new, named)
        old, new, named = fixture()
        old['constants'][h.NEW] = h.HOIST
        with self.assertRaises(ValueError):
            h.check_kernel(old, new, named)

    def test_displaced_history(self):
        for index in [0, 1]:
            old, new, named = fixture()
            new['terms']['DEFINITION'].insert(0, new['terms']['DEFINITION'][index])
            with self.assertRaises(ValueError):
                h.check_kernel(old, new, named)
        old, new, named = fixture()
        new['terms']['DEFINITION'][-1]['free_variables'] = 1
        with self.assertRaises(ValueError):
            h.check_kernel(old, new, named)

    def test_different_well_typed_definitions(self):
        for direction in ['named', 'primitive']:
            old, new, named = fixture()
            build = ('c', h.NEW, h.HOIST)
            ds = ('v', 'ds', h.DECLS)
            nil = ('c', 'NIL', h.INDEX)
            if direction == 'named':
                wrong = h._all([ds], _eq(h.INDEX, _app(build, ds), nil))
                named[h.DECL] = serialize(wrong).hex()
            else:
                wrong = _eq(h.HOIST, build, ('l', ds, nil))
                new['terms']['DEFINITION'][0] = _term(serialize(wrong).hex(), new['types'], new['constants'], 0)
            with self.assertRaisesRegex(ValueError, 'wrong hoist equation'):
                h.check_kernel(old, new, named)


if __name__ == '__main__':
    unittest.main()
