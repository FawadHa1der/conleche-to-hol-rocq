"""Check the four immutable Main archives. No proof programs or live build paths."""
from pathlib import Path
import unittest
import rocq_refused_copies as r


class MainRefusals(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        evidence = r.REPO / r.EVIDENCE
        parent = (evidence / r.MAIN_PARENT / 'build.tar.gz').read_bytes()
        if r.digest(parent) != '57e34cec35be55b3313ec2ebb6a28a1b02bf798664a03af861fd6194ee99e493':
            raise ValueError('different Main compile archive')
        _, cls.parent = r.archive.read_base(parent)
        cls.runs = {}
        for name, pins in r.MAIN_PINS.items():
            records = {k: (evidence / name / k).read_bytes() for k in pins}
            if any(r.digest(records[k]) != v for k, v in pins.items()):
                raise ValueError('different published evidence')
            root, tree = r.archive.read_base(records.pop('build.tar.gz'))
            if root != name:
                raise ValueError('different Main build')
            cls.runs[name] = (tree, records)

    def test_only_two_refusals_are_selectable(self):
        for invalid in [0, 1, 4, True, '2']:
            with self.assertRaises(ValueError):
                r.selection(invalid)
        self.assertEqual(r.selection(None).old, r.OLD)
        self.assertNotEqual(r.selection(2).index, r.selection(3).index)

    def test_complete_object_lineages(self):
        self.assertEqual(r.digest(self.parent['identity.json'].data), r.MAIN_IDENTITY)
        for i in (2, 3):
            case = r.selection(i)
            source = r.verify_run(case, case.old, *self.runs[case.old])
            checked = r.verify_run(case, case.checked, *self.runs[case.checked])
            self.assertEqual(source, checked)
            self.assertEqual(len(source), 1743)
            for leaf, (digest, origin, _) in source.items():
                path = 'compiled/' + leaf[:-3] + '.json'
                refused = r.parse(self.runs[case.old][0][path].data)
                original = self.parent[path].data
                self.assertEqual(origin, r.MAIN_PARENT)
                self.assertEqual(r.digest(original), refused['origin_marker']['sha256'])
                self.assertEqual(r.parse(original)['object_sha256'], digest)

    def test_reject_rehashed_running_kernel_and_false_refusals(self):
        for i in (2, 3):
            case = r.selection(i)
            source, records = self.runs[case.old]
            for patch in [dict(leader={'pid': 1}), dict(exit_code=1), dict(status='command_failed'),
                          dict(policy={'rss_cap_bytes': 2**30, 'reserve_bytes': 7 * 2**30})]:
                tree = source.copy()
                result = r.parse(tree['result.json'].data)
                cmd = result['commands'][-1]
                path = str(Path(cmd['receipt']).relative_to(r.BASE / case.old))
                raw = r.encode(dict(r.parse(tree[path].data), **patch))
                cmd['receipt_sha256'] = r.digest(raw)
                tree[path] = r.archive.Entry(0o444, 0, raw)
                tree['result.json'] = r.archive.Entry(0o600, 0, r.encode(result))
                with self.assertRaises(ValueError):
                    r.verify_run(case, case.old, tree, records)

    def test_wrong_success_terminal(self):
        case = r.selection(2)
        tree, records = self.runs[case.checked]
        changed = records.copy()
        terminal = r.parse(changed['terminal-tool-return.json'])
        terminal['result']['exit_code'] = 1
        changed['terminal-tool-return.json'] = r.encode(terminal)
        with self.assertRaisesRegex(ValueError, 'did not exit'):
            r.verify_run(case, case.checked, tree, changed)
