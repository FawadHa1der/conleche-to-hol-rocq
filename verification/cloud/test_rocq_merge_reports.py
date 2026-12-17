import unittest

import rocq_merge_reports as merge


class Reports(unittest.TestCase):
    def setUp(self):
        self.batch = merge.Batch('check', 'origin', 'Joined', 2, 3, ('one', 'two'))
        self.origin = dict(modules={'Base':{},'Audited':{}}, targets=['Base','Audited'])
        self.old = dict(modules={**self.origin['modules'], 'First':{'imports':['Base']},
                                 'Second':{'imports':['First']}}, targets=[*self.origin['targets']])
        self.inputs = []
        for group, module, leaves in [('One','First',['a','b']), ('Two','Second',['a'])]:
            entries = {module:[f'ConLeche.{module}.{module}.{leaf}' for leaf in leaves]}
            data = merge.report(entries)
            sha = merge.digest(data)
            self.old['targets'].extend([module,group])
            self.old['modules'][group] = dict(path='rocq/'+group+'.v', imports=[module], sha256=sha)
            self.inputs.append((dict(report=group, queries=entries, names=len(leaves), files=1,
                                     report_sha256=sha, **merge.joint.FLAGS),data))
        for row in self.origin['modules'].values():
            row['imports'] = []

    def join(self):
        return merge.combine(self.batch, self.old, self.origin, self.inputs)

    def check(self, mutate):
        targets, data, queries, groups = self.join()
        modules = {m:dict(row) for m,row in self.old['modules'].items() if m not in groups}
        modules['Joined'] = dict(path='rocq/Joined.v', imports=['First','Second'], sha256=merge.digest(data))
        new = dict(targets=list(targets), modules=modules)
        mutate(new)
        merge.compare(self.old, new, groups, targets, queries)

    def test_inventory(self):
        targets, data, q, groups = self.join()
        self.assertEqual(targets, ['Base','Audited','First','Second','Joined'])
        self.assertEqual(groups,['One','Two'])
        self.assertEqual(list(q['queries']), ['First','Second'])
        self.assertEqual(data.count(b'Print Assumptions'), 1)
        self.assertEqual(data.split(b'Print Assumptions ')[1].strip()[:-1].split(),
                         [b'ConLeche.First.First.a',b'ConLeche.First.First.b',b'ConLeche.Second.Second.a'])
        self.check(lambda _: None)

    def test_wrong_order(self):
        self.inputs.reverse()
        with self.assertRaises(RuntimeError):
            self.join()

    def test_dropped_group(self):
        self.inputs.pop()
        with self.assertRaises(RuntimeError):
            self.join()

    def test_not_report_only(self):
        record, data = self.inputs[0]
        data += b'Lemma extra : True. Proof. exact I. Qed.\n'
        self.old['modules']['One']['sha256'] = record['report_sha256'] = merge.digest(data)
        self.inputs[0] = record,data
        with self.assertRaises(RuntimeError):
            self.join()

    def test_altered_name(self):
        self.inputs[0][0]['queries']['First'][0] += 'x'
        with self.assertRaises(RuntimeError):
            self.join()

    def test_protect_compiled(self):
        self.origin['modules']['One'] = self.old['modules']['One']
        with self.assertRaises(RuntimeError):
            self.join()

    def test_imported(self):
        self.old['modules']['Second']['imports'].append('One')
        with self.assertRaises(RuntimeError):
            self.join()

    def test_altered_dependency(self):
        with self.assertRaises(RuntimeError):
            self.check(lambda new: new['modules']['Second'].update(imports=['Base']))

    def test_lost_target(self):
        with self.assertRaises(RuntimeError):
            self.check(lambda new: new['targets'].remove('Audited'))

    def test_unreported_module(self):
        with self.assertRaises(RuntimeError):
            self.check(lambda new: new['modules']['Joined'].update(imports=['First']))


if __name__ == '__main__':
    unittest.main()
