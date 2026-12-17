"""Synthetic final trace for adversarial tests only. It carries no proof credit."""
from copy import deepcopy
import unittest

import hol_knot_final_segment as s
from hol_stage2_inductives import _eq
from hol_stage2_linux_audit_v1 import BOOL, _alpha
from test_hol_knot_final import synthetic_trace

f = s.final


def prior():
    rows = s.semantic.root({})['ordered_units']
    names = {r['unit'] for r in rows}
    needs = {u for row in rows[s.FIRST-1:] for u in row['dependency_units']}
    prefix = [rows[i-1]['unit'] for i in s.semantic.schedule(1,s.FIRST-1)]
    return prefix + sorted(needs - names) + [s.knot.ARITH_UNIT,s.irun.ARITH,s.byte.ARITH,
                                             s.committed.AUDITOR,s.committed.TERMINAL]


def add_inherited(state):
    committed = s.committed
    model = committed.model
    base = committed.base
    constants,types = {},{}
    for row in base.scan.types.SCHEMAS.values():
        types[row[2][1]] = len(row[2][2])
    types.update(dict.fromkeys([*s.byte.types.SPECS,*committed.reg.SPECS,s.irun.sources.SPLIT],0))
    for name in set(base.previous.previous.previous.HISTORY_HEADS) | set(s.semantic.FUTURE):
        constants[name] = BOOL
    constants.update(committed.SIGNATURES)
    constants[model.GOOD] = model.good_type(model.ERR_VAR,model.GROUP_VAR)

    def predicate(name,ty,body):
        constants[name] = ty
        equation = _alpha(_eq(ty,('c',name,ty),body))
        state['terms']['DEFINITION'].append(dict(free_variables=0,alpha=equation))

    for i in (568,1308,1314,1349):
        _,name,_,_ = s.irun.sources.SPECS[i]
        ty,body,_ = s.irun.audit.relation(i)
        predicate(name,ty,body)
    predicate(model.HEAD,model.HEAD_TYPE,model.model()[1][0])
    for table,pairs,extra in [('constants','constant_rows',constants),('types','type_rows',types)]:
        for name,ty in sorted(extra.items()):
            if name not in state[table]:
                state[table][name] = ty
                state[pairs].append((name,ty))


def complete():
    """Combine the earlier protocol fixture with inherited typed predicate bodies."""
    names = prior()
    plan,_,_,_ = s.extension(names,{})
    old,new,plan,rows,names,units = synthetic_trace(plan,names)
    for state in (old,new):
        add_inherited(state)
    return old,new,plan,rows,names,units


class Fixture(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = complete()

    def test_inventory(self):
        result = s.audit_records(*self.data)
        self.assertEqual(len(result['exports']),77)
        self.assertEqual(len(result['declarations']),67)
        self.assertEqual(len(result['witnesses']),2)
        self.assertEqual(result['inherited_body_sha256'],s.committed.REGISTERED_BODY_SHA256)
        self.assertEqual(result['abbreviations']['snapshots'],16)
        self.assertEqual(result['callback_projections'],f.PROJECTIONS)
        self.assertEqual(result['registrations']['new_constants'],71)
        self.assertEqual(result['registrations']['new_definitions'],69)
        self.assertEqual(result['registrations']['new_types'],{f.NAME:0})
        self.assertFalse(result['full_port_complete'] or result['proof_acceptance'])

    def test_inherited_predicates(self):
        original = self.data[0]
        for i in range(5):
            altered = deepcopy(original)
            del altered['terms']['DEFINITION'][i]
            with self.subTest(i=i),self.assertRaises(ValueError):
                s.inherited(altered)
        altered = deepcopy(original)
        altered['constants'][s.committed.model.WORKER] = BOOL
        with self.assertRaises(ValueError):
            s.inherited(altered)


if __name__ == '__main__':
    unittest.main()
