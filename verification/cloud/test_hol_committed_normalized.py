"""No HOL loading. Exercise both reversible stages and the ordered 13-witness audit."""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import tempfile
import unittest

from hol_stage2_linux_audit_v1 import BOOL
import hol_knot_committed_normalized as n
from test_hol_committed_fixture import complete


class Normalized(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.args = complete()
        cls.prior = cls.args[4]
        cls.plan,cls.files,cls.units,cls.opens = n.extension(cls.prior,{})

    def test_pins_and_required_normalization(self):
        self.assertEqual(self.plan,n.selection(self.prior,{}))
        self.assertEqual(self.plan,self.args[2])
        self.assertEqual(n.PLAN,n.history.digest(self.plan))
        self.assertEqual(n.OBSERVER,sha256(n.render(self.plan)).hexdigest())
        self.assertEqual(n.CONTINUATION,sha256(n.continuation(self.plan,self.units)).hexdigest())
        self.assertFalse(any(self.opens.values()))
        self.assertEqual(len(self.units),14)
        self.assertEqual(len(self.files),14)
        self.assertEqual(len(n.summary()['tactic_changes']),6)
        self.assertEqual(n.summary()['relation_witnesses'],7)
        self.assertEqual(n.summary()['statements_changed'],0)
        self.assertEqual(n.summary()['registered_body_sha256'],n.REGISTERED_BODY_SHA256)
        default = n.base.selection(self.prior,{})
        for operation in (n.check_plan,n.render):
            with self.assertRaises(ValueError):
                operation(default)
        with self.assertRaises(ValueError):
            n.continuation(default,self.units)

    def test_original_sources_and_inversion(self):
        summary = n.summary()
        self.assertEqual(sorted(summary['changed_modules']),sorted(summary['staged_source_sha256']))
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder).resolve(strict=True)
            for name,data in self.files.items():
                (path/name).write_bytes(data)
            n.staged_bindings(path,self.plan)
            for name in summary['changed_modules']:
                target = path/(name.lower()+'.ml')
                data = target.read_bytes()
                raw = n.norm.restore(data) if name == n.reg.UNIT else n.publication.restore(data,step=True)
                self.assertEqual(sha256(raw).hexdigest(),summary['original_source_sha256'][name])
                self.assertEqual(sha256(data).hexdigest(),summary['staged_source_sha256'][name])
                target.write_bytes(raw)
                with self.assertRaises(ValueError):
                    n.staged_bindings(path,self.plan)
                target.write_bytes(data)
            pub = path/(n.reg.OWNER.lower()+'.ml')
            raw = n.publication.restore(pub.read_bytes(),step=True)
            pub.write_bytes(n.publication.repair(raw,step=False))
            with self.assertRaises(ValueError):
                n.staged_bindings(path,self.plan)

    def test_required_evidence(self):
        report = n.audit_records(*self.args)
        delta = report['registrations']
        self.assertTrue(report['diagnostic_normalization'])
        self.assertEqual(len(report['witnesses']),6)
        self.assertEqual(len(report['auxiliary_witnesses']),13)
        self.assertEqual(list(report['auxiliary_witnesses']),n.reg.names(self.plan))
        self.assertEqual(delta['registered_witnesses'],n.reg.EXPANDED)
        self.assertEqual(report['registered_body_sha256'],n.REGISTERED_BODY_SHA256)
        self.assertEqual(delta['registered_body_sha256'],n.REGISTERED_BODY_SHA256)
        self.assertFalse(report['full_port_complete'] or report['proof_acceptance'])

    def test_reject_missing_proofs(self):
        old,new,plan,rows,prior,units = self.args
        for name in [*n.reg.ORIGINAL,*n.reg.EXPANDED,n.reg.EQUIV]:
            damaged = [row for row in rows if row[:2] != [n.TAG+'WITNESS',name]]
            self.assertEqual(len(damaged),len(rows)-1)
            with self.subTest(name=name),self.assertRaises(ValueError):
                n.audit_records(old,new,plan,damaged,prior,units)
        damaged = deepcopy(rows)
        triple = next(row for row in damaged if row[0] == n.TAG+'REGISTER')
        triple[2:] = [next(row[-1] for row in rows if row[:2] == [n.TAG+'WITNESS',name])
                      for name in n.reg.ORIGINAL]
        with self.assertRaises(ValueError):
            n.audit_records(old,new,plan,damaged,prior,units)

    def test_reject_wrong_prior_and_hidden_type(self):
        old,new,plan,rows,prior,units = self.args
        for name in n.SIGNATURES:
            invalid = dict(old,constants={**old['constants'],name:BOOL})
            with self.subTest(name=name),self.assertRaisesRegex(ValueError,'dependency signatures'):
                n.audit_records(invalid,new,plan,rows,prior,units)
        damaged = deepcopy(new)
        changed = next(row for row in damaged['terms']['DEFINITION']
                       if row['alpha'][1][2][1] == n.model.HEAD)
        changed['alpha'] = (*changed['alpha'][:2],n.model._alpha(n.model.model()[0][0]))
        with self.assertRaisesRegex(ValueError,'unreflected type variable'):
            n.audit_records(old,damaged,plan,rows,prior,units)


if __name__ == '__main__':
    unittest.main()
