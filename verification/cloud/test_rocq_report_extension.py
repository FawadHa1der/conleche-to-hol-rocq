"""Offline tests using published plans and source. No live builds or proof tools."""
from copy import deepcopy
from unittest import TestCase, main
from unittest.mock import patch
from types import SimpleNamespace

import rocq_report_extension as ext
from rocq_joint_review import EVIDENCE, encode, pinned, read


class ReportTests(TestCase):
    @classmethod
    def setUpClass(cls):
        v1 = EVIDENCE / 'agua-worker-presize-build-v1'
        cls.old = pinned((EVIDENCE / 'agua-worker-pins-build-v3/coverage.json').read_bytes(),
            'edba12a7e264cfde4a295067f4a2e541a20a9764cb74f4325ea5d4e10e224a3c')
        cls.prior = pinned((EVIDENCE / 'agua-worker-presize-build-v2/coverage.json').read_bytes(),
            'e53264a9d5e3d839952e8aafb29e518d153a11cc7c28ae765e0e4e538b19a7c5')
        cls.cat = pinned((v1 / 'comparison.json').read_bytes(),
            '707302520e684738f84f7951b35cdcfbeb370ac50c506e542336a46a9637a186')
        cls.man = pinned((v1 / 'queries.json').read_bytes(),
            'deb55b8446e28f083132c435f21fc16b1add0c70282dc0ae60d3d82ecd3c9abf')
        cls.direct = list(cls.cat['groups'])[:4]
        cls.want = (20, 338, 1715, cls.prior['group_sha256'])
        cls.preview = (v1 / 'reports-preview.json').read_bytes()

    def test_reproduce_predecessor(self):
        with patch.object(ext.joint, 'project', side_effect=AssertionError('no live build')):
            new = ext.verify(self.old, self.cat, self.man, self.direct, self.want)
        self.assertEqual(encode(new), self.preview)
        self.assertTrue(new['source_only'])
        self.assertFalse(new['recursive_kernel_checked'])
        self.assertNotIn('closed_commands', new)

    def test_all_previous_names(self):
        groups, bundles = ext.inherited(self.prior)
        self.assertEqual((len(bundles), len(groups)), (12, 20))
        self.assertEqual(ext.summary(groups)['group_sha256'], self.want[3])
        self.assertEqual(sum(map(len,groups.values())), 1715)
        self.assertEqual(bundles[self.man['report']], self.man)

    def test_wrong_prior(self):
        for key, value in [('distinct_names', 1714), ('distinct_files', 339),
                           ('group_sha256', '0'*64), ('closed_commands', 19),
                           ('source_only', True), ('recursive_kernel_checked', True),
                           ('full_port_complete', True), ('proof_acceptance', True)]:
            with self.subTest(key=key), self.assertRaises(RuntimeError):
                ext.inherited(dict(self.prior, **{key:value}))

    def test_every_previous_report_field(self):
        ext.retained(self.old, self.prior['reports'])
        for key, row in self.prior['reports'].items():
            for field in row:
                changed = deepcopy(self.prior['reports'])
                changed[key][field] += ' '
                with self.subTest(key=key, field=field), self.assertRaises(RuntimeError):
                    ext.retained(self.prior, changed)
            with self.subTest(key=key), self.assertRaises(RuntimeError):
                ext.retained(self.prior, {n:v for n,v in self.prior['reports'].items() if n != key})

    def test_source_suffixes(self):
        data = ext.source(self.direct[0])
        for suffix in (b'\n', b'Check nat.\n', data):
            with self.assertRaises(RuntimeError):
                ext.terminal(data+suffix)
        with self.assertRaises(RuntimeError):
            ext.inherited(self.prior, lambda k: b' ' + ext.source(k))
        with self.assertRaises(RuntimeError):
            ext.inherited(self.prior, lambda k: ext.source(k).replace(b'Print', b'PrInt'))

    def test_wrong_new_report(self):
        for key, value in [('files',11), ('names',72), ('report',self.direct[0]),
                           ('report_sha256','0'*64), ('proof_acceptance',True),
                           ('queries', dict(reversed(list(self.man['queries'].items()))))]:
            with self.subTest(key=key), self.assertRaises(RuntimeError):
                ext.additions(self.cat, dict(self.man, **{key:value}), self.direct)

    def test_changed_order(self):
        for key in self.cat['groups']:
            changed = deepcopy(self.cat)
            changed['groups'][key].reverse()
            self.assertNotEqual(changed,self.cat)
            with self.subTest(key=key), self.assertRaises(RuntimeError):
                ext.additions(changed,self.man,self.direct)
        with self.assertRaises(RuntimeError):
            ext.additions(self.cat,self.man,self.direct[::-1])

    def test_different_modules(self):
        wrong = deepcopy(self.cat)
        wrong['groups'][self.direct[0]][0] = wrong['groups'][self.direct[1]][0]
        with self.assertRaises(RuntimeError):
            ext.additions(wrong,self.man,self.direct)

    def test_missing_or_overlapping(self):
        with self.assertRaises(RuntimeError):
            ext.verify(self.prior,self.cat,self.man,self.direct,self.want)
        with self.assertRaises(RuntimeError):
            ext.additions(dict(self.cat,new_queries=111),self.man,self.direct)
        with self.assertRaises(RuntimeError):
            ext.summary({'a':['ConLeche.A.A.f'], 'b':['ConLeche.A.A.f']})

    def test_scope(self):
        for i in range(4):
            wrong = list(self.want)
            wrong[i] = None
            with self.assertRaises(RuntimeError):
                ext.verify(self.old,self.cat,self.man,self.direct,wrong)

    def finish(self, alter=None, change=None, name=None, mutate=None):
        build = self.prior['build']
        comparison = read(EVIDENCE/build/'comparison.json')
        targets = comparison['roots'][:]
        origin = dict(name=build,plan_sha256=comparison['matched_plan_sha256'],
                      source_pins_sha256=comparison['matched_pins_sha256'])
        modules = {k:dict(sha256=ext.digest(ext.source(k))) for k in
                   self.prior['groups'].keys() | self.cat['groups'].keys()}
        plan = dict(modules=modules,targets=targets)
        if alter:
            alter(origin, plan)
        selection = SimpleNamespace(info={'origins':[origin]}, plan=plan)
        previous = deepcopy(self.prior['reports'])
        if mutate:
            mutate(previous)

        def record(_, key, pin, groups):
            raw = previous[key]
            self.assertEqual(pin, raw['source_sha256'])
            self.assertEqual(groups, [ext.terminal(ext.source(key))])
            return dict(raw, closed=1, timings=[raw['timing']])

        def independent(_, group):
            raw = previous[group['report']]
            return dict(closed=True,names=group['names'],receipt_sha256=raw['receipt_sha256'],
                        command_log_sha256=raw['log_sha256'],timing=raw['timing'])

        verified = dict(compile_only=True, result=self.prior['result_sha256'])
        with patch.object(ext.joint, 'project', return_value=selection), \
             patch.object(ext.joint, 'compiler_pin', return_value=(verified, None)), \
             patch.object(ext, 'review', side_effect=record) as direct, \
             patch.object(ext, 'checked_report', side_effect=independent) as paired:
            result = ext.verify(self.old, self.cat, self.man, self.direct, self.want, name or build,
                                (build, change or comparison))
        self.assertEqual(direct.call_count, 20)
        self.assertEqual(paired.call_count, 12)
        return result

    def test_simulated_closed_run(self):
        self.assertEqual(self.finish(), self.prior)

    def test_wrong_build_or_graph(self):
        with self.assertRaises(RuntimeError):
            self.finish(name='wrong-origin')
        for key in ('name', 'plan_sha256', 'source_pins_sha256'):
            with self.subTest(key=key), self.assertRaises(RuntimeError):
                self.finish(alter=lambda o,p: o.update({key:'wrong'}))
        with self.assertRaises(RuntimeError):
            self.finish(change=self.cat)
        with self.assertRaises(RuntimeError):
            self.finish(alter=lambda o,p:p['targets'].pop())
        with self.assertRaises(RuntimeError):
            self.finish(alter=lambda o,p:p['modules'][self.direct[0]].update(sha256='0'*64))
        with self.assertRaises(RuntimeError):
            self.finish(mutate=lambda rows:next(iter(rows.values())).update(log_sha256='0'*64))

    def test_independent_record_disagrees(self):
        key = self.man['report']
        names = [q for g in self.man['queries'].values() for q in g]
        prior = self.prior['reports'][key]
        checked = dict(prior, closed=1, timings=[prior['timing']])
        independent = dict(closed=True, names=len(names), receipt_sha256=prior['receipt_sha256'],
                           command_log_sha256=prior['log_sha256'], timing=prior['timing'])
        with patch.object(ext, 'review', return_value=checked):
            def call(record):
                with patch.object(ext, 'checked_report', return_value=record):
                    return ext.verify_record('example', key, names, prior['source_sha256'], self.man)
            self.assertEqual(call(independent),prior)
            for field in independent:
                with self.subTest(field=field), self.assertRaises(RuntimeError):
                    call(dict(independent,**{field:None}))
            checked['closed'] = 0
            with self.assertRaises(RuntimeError):
                call(independent)


if __name__ == '__main__':
    main()
