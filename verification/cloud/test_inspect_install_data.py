from pathlib import Path
import tempfile
import unittest

import inspect_install_data as check


class DataFrame(unittest.TestCase):
    draft = check.ROOT / 'rocq/AguaLInstallDataFrame.v'

    def test_source(self):
        report = check.inspect(self.draft)
        self.assertEqual(report['functions'],1819)
        self.assertEqual([len(report[n][k]) for n in ('67','68')
                          for k in ('direct','excluded')], [3,19,19,38])

    def test_all_write_forms(self):
        for inst in ('St64','St64T','St32T','Copy64 (AguaL.Tier','Copy8W (AguaL.Plain'):
            with self.subTest(instruction=inst):
                writes,_ = check.footprint('AguaL.'+inst+' 68%nat')
                self.assertEqual(writes,{68})
        self.assertEqual(check.footprint('AguaL.Copy64 (AguaL.Plain 1%nat) i (AguaL.Tier 68%nat t) j n')[0], {1})

    def test_unparsed_operation(self):
        for op in ['AguaL.St64T x','AguaL.Copy64 dst','AguaL.Call [] fn']:
            with self.subTest(op=op), self.assertRaises(ValueError):
                check.footprint(op)

    def test_recursion(self):
        calls={'a':{'b'}, 'b':{'a','c'}, 'c':{'c'}, 'd':{'d'}}
        writes={name:({68} if name=='c' else set()) for name in calls}
        self.assertEqual(check.closure(68,writes,calls),(['c'],['a','b','c']))

    def test_forged_lists(self):
        with tempfile.TemporaryDirectory() as d:
            fake=Path(d)/'draft.v'
            for name in ('lp_put','decl_cv','iw_reset'):
                with self.subTest(name=name):
                    fake.write_text(self.draft.read_text().replace('"'+name+'"','"wrong"'))
                    with self.assertRaisesRegex(ValueError,'mismatch'):
                        check.inspect(fake)


if __name__=='__main__':
    unittest.main()
