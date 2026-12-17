"""Tests on isolated source fragments and synthetic receipts. No proof job."""
import json
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import rocq_group_report as group

CLOSED = (b'Closed under the global context\n'
          b'Chars 5284 - 5437 [Print~Assumptions~ConLeche.X64...] 33.712 secs (33.1u,0.55s)\n')


class Queries(unittest.TestCase):
    def test_preserve_prefix_and_qualification(self):
        prefix = b'Module A.\nEnd A.\n'
        body, names = group.split_query('A', prefix + b'Print Assumptions A.x\n  A.y.\n')
        self.assertEqual(prefix, body)
        self.assertEqual(names, ['ConLeche.A.A.x', 'ConLeche.A.A.y'])
        text = group.report({'A': names, 'B': ['ConLeche.B.B.x']}).decode()
        self.assertEqual(text.split(group.QUERY)[1][:-2].split(), names + ['ConLeche.B.B.x'])
        self.assertEqual(text.count(group.QUERY), 1)

    def test_wrong_scope_or_extra_command(self):
        for name in ('B.x', 'A.y A.y', 'x', 'A.x. Abort', 'A.sub.x', 'A.x. Print Assumptions A.y'):
            source = ('Module A.\nEnd A.\nPrint Assumptions ' + name + '.\n').encode()
            with self.subTest(name=name), self.assertRaises(RuntimeError):
                group.split_query('A', source)
        for entries in ({}, {'A': []}, {'A': ['ConLeche.A.A.x'] * 2}, {'B': ['ConLeche.A.A.x']}):
            with self.assertRaises(RuntimeError):
                group.report(entries)

    def test_preserve_entire_dependencies(self):
        base = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.enterContext(patch.object(group, 'ROOT', base))
        (base / 'rocq').mkdir()
        raw = {'A': b'Module A.\nEnd A.\nPrint Assumptions A.x.\n',
               'B': b'Module B.\nEnd B.\n',
               'C': b'Module C.\nEnd C.\nPrint Assumptions C.y.\n'}
        rows = {}
        for name, source in raw.items():
            relative = 'rocq/' + name + '.v'
            (base / relative).write_bytes(source)
            rows[name] = dict(path=relative, imports=[], sha256=group.digest(source))
        old = dict(modules=rows, order=list(rows), targets=list(rows))
        self.enterContext(patch.object(group.joint, 'project', side_effect=lambda ns: SimpleNamespace(
            plan=old if ns == ['old'] else {'modules': {}})))
        self.enterContext(patch.object(group.subprocess, 'check_output',
                                       side_effect=lambda args, cwd: raw[Path(args[-1]).stem]))
        args = ('old', 'origin', 'b'*40, 'Q')
        for keep in ([], ['B', 'B'], ['B', 'Z'], ['A', 'B', 'C']):
            with self.assertRaises(RuntimeError):
                group.verify(*args, stage=True, preserve=keep)
            self.assertFalse((base/'rocq/Q.v').exists())
        record = group.verify(*args, stage=True, preserve=['B', 'C'])
        self.assertEqual(record, group.verify(*args, preserve=['C', 'B']))
        self.assertEqual(record['queries'], {'A': ['ConLeche.A.A.x']})
        self.assertEqual(record['preserved'], {k: group.digest(raw[k]) for k in ['B', 'C']})
        for name in ['B', 'C']:
            path = base / rows[name]['path']
            self.assertEqual(path.read_bytes(), raw[name])
            path.write_bytes(raw[name] + b' ')
            with self.assertRaises(RuntimeError):
                group.verify(*args, preserve=['B', 'C'])
            path.write_bytes(raw[name])

    def test_closed(self):
        self.assertIn('33.712 secs', group.closed_context(CLOSED))
        for raw in (b'', b'Axioms:\n' + CLOSED, CLOSED * 2, CLOSED + b'Other\n',
                    CLOSED.replace(b'Print', b'Check'), CLOSED.replace(b'Closed', b'Open')):
            with self.assertRaises(RuntimeError):
                group.closed_context(raw)

    def test_review_bound_to_original_source_and_log(self):
        base = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.enterContext(patch.object(group, 'ROOT', base))
        self.enterContext(patch.object(group.joint, 'BASE', base))
        record = dict(report='Q', queries={'A': ['ConLeche.A.A.p']}, files=1, names=1, **group.joint.FLAGS)
        query = group.report(record['queries'])
        record['report_sha256'] = group.digest(query)
        build = base / 'build'
        attempt = build / 'evidence' / 'attempt'
        attempt.mkdir(parents=True)
        for path in [base / 'rocq', build / 'compiled']:
            path.mkdir()
        for path in (base/'rocq', build):
            (path/'Q.v').write_bytes(query)
        out = build / 'Q.vo'
        out.write_bytes(b'fixture')
        log = attempt / 'command.log'
        log.write_bytes(CLOSED)
        path = attempt / 'receipt.json'
        receipt = dict(command=[str(group.joint.PREFIX/'bin/coqc'), '-q', '-time', '-R', '.', 'ConLeche', 'Q.v'],
                       cwd=str(build), failure=None, exit_code=0, status='command_passed_not_proof_accepted',
                       inputs={str(build/'Q.v'):group.digest(query)}, outputs={str(out):group.joint.sha(out)},
                       evidence_files={'command.log':group.digest(CLOSED)}, **group.joint.FLAGS)
        path.write_text(json.dumps(receipt))
        marker = dict(module='Q', dependencies={'A':{}}, object_sha256=group.joint.sha(out),
                      source_sha256=group.digest(query), receipt=str(path),
                      receipt_sha256=group.joint.sha(path), **group.joint.FLAGS)
        dest = build / 'compiled' / 'Q.json'
        dest.write_text(json.dumps(marker))
        self.assertTrue(group.checked_report(build, record)['closed'])
        for f in (path, log, out, build/'Q.v', base/'rocq'/'Q.v'):
            prior = f.read_bytes()
            f.write_bytes(prior + b' ')
            with self.subTest(file=f.name), self.assertRaises(RuntimeError):
                group.checked_report(build, record)
            f.write_bytes(prior)
        for patch_value in (dict(names=2), dict(queries={'A':['ConLeche.A.A.q']})):
            with self.assertRaises(RuntimeError):
                group.checked_report(build, dict(record, **patch_value))


if __name__ == '__main__':
    unittest.main()
