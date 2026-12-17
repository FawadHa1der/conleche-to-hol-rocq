"""Read-only adversarial checks on the published signature experiment."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parent))
import review_signature as r


class Signature(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = r.archive()
        cls.pid = r.launch(cls.files)
        cls.commands = r.json.loads(cls.files['diagnostic.json'])['commands']
        cls.log = r.receipts(cls.files,cls.pid,cls.commands)

    def test_signature(self):
        result = r.crosscheck(self.log)
        self.assertEqual(result['normalized_body_sha256'],r.BODY)
        self.assertEqual(result['goodB_generalized'],['ds','result','B','slots','k','vis'])
        self.assertEqual(result['goodB_arguments'],['ds','B','slots','vis','k','result'])
        self.assertFalse(result['proof_acceptance'] or result['accepted_units'] or result['full_port_complete'])

    def test_missing_or_replaced_witnesses(self):
        cases = [(b'FC1393_REJECTED',b'FC1393_FAILURE'),(b'FC1393_UNCHANGED',b'FC1393_CHANGED'),
                 (b'FC1393_GOOD_QUOTE',b'FC1393_WRONG'),(b'FC1393_DONE\tNO_CREDIT',b'FC1393_DONE\tCREDIT'),
                 (r.EXPANDED[0].encode(),b'wrong'),(r.NAMES[0].encode(),b'other')]
        for old,new in cases:
            with self.subTest(old=old),self.assertRaises(ValueError):
                r.crosscheck(self.log.replace(old,new,1))

    def test_equivalence(self):
        rows = self.log.splitlines(keepends=True)
        witness = b'FC1393_WITNESS\t'
        original = next(line.split(b'\t')[-1] for line in rows if line.startswith(witness+r.NAMES[0].encode()))
        idx = next(i for i,line in enumerate(rows) if line.startswith(witness+r.EQUIV.encode()))
        rows[idx] = rows[idx].rsplit(b'\t',1)[0]+b'\t'+original
        with self.assertRaisesRegex(ValueError,'equivalence'):
            r.crosscheck(b''.join(rows))

    def test_archive_binding(self):
        for key in self.files:
            if key in ('diagnostic.json','trial.json','diagnose.ml'):
                continue
            with self.subTest(key=key),self.assertRaises(ValueError):
                r.receipts({**self.files,key:self.files[key]+b' '},self.pid,self.commands)


if __name__ == '__main__':
    unittest.main()
