"""Offline invariants for a single-source diagnostic. No proof jobs."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import rocq_focus as focus
import rocq_focus_exit as monitor


class Focus(unittest.TestCase):
    def setUp(self):
        self.base = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.origin, self.build = self.base/'origin', self.base/'build'
        for folder in [self.origin, self.build]:
            folder.mkdir()
        self.obj = self.origin/'A.vo'
        self.obj.write_bytes(b'fixture')
        self.enterContext(patch.object(focus, 'NATIVE', self.base))
        self.plan = dict(order=['A', 'B', 'C'], modules={
            'A': dict(imports=[]), 'B': dict(imports=['A']), 'C': dict(imports=['B'])})
        self.result = dict(schema='rocq_incremental_linux_result_v1', status='failed',
                           compile_only=True, recursive_kernel_checked=False, partial_certificate_issued=False,
                           compiled_modules=[], reused_modules=['A'], failed_modules={'B': 1},
                           commands=[1], blocked_modules={'C': ['B']}, **focus.FLAGS)
        self.good = f'B.vo B.glob B.required_vo: B.v {self.obj}\nB.vos: B.v\n'

    def test_selection(self):
        self.assertEqual(focus.selection(self.result, self.plan, 'B'), {'A'})
        for change in (dict(commands=[]), dict(proof_acceptance=True), dict(status='passed'),
                       dict(compile_only=False), dict(reused_modules=['A', 'A']),
                       dict(failed_modules={'A': 2, 'B': 1}, reused_modules=[]),
                       dict(blocked_modules={}), dict(recursive_kernel_checked=True)):
            with self.subTest(change=change), self.assertRaises(RuntimeError):
                focus.selection(dict(self.result, **change), self.plan, 'B')
        for other in ('A', 'C'):
            with self.assertRaises(RuntimeError):
                focus.selection(self.result, self.plan, other)

    def test_paths(self):
        self.assertEqual(focus.location(self.build), self.build)
        link = self.base/'link'
        link.symlink_to(self.origin)
        for path in [self.origin/'nested', self.base/'UPPER', Path('trial'), link]:
            with self.assertRaises(RuntimeError):
                focus.location(path)

    def test_objects(self):
        self.assertEqual(focus.inventory(self.origin, {'A'}), [self.obj])
        with self.assertRaises(RuntimeError):
            focus.inventory(self.origin, {'A', 'X'})
        folder = self.origin/'nested'
        folder.mkdir()
        for item in [folder/'A.vo', self.origin/'B.vo', self.origin/'B.vio', self.origin/'B.vos']:
            item.write_bytes(b'unwanted')
            with self.assertRaises(RuntimeError):
                focus.inventory(self.origin, {'A'})
            item.unlink()
        (folder/'other').symlink_to(self.build)
        with self.assertRaises(RuntimeError):
            focus.inventory(self.origin, {'A'})

    def test_adjacency(self):
        def check(text):
            focus.dependency_row(text, self.build, self.origin, 'B', ['A'])
        check(self.good)
        check(self.good.replace('B.v ', 'B.v ' + chr(92) + '\n '))
        (self.build/'A.vo').write_bytes(b'wrong')
        for text in ('', self.good * 2, self.good.replace('B.vo', 'X.vo'),
                     self.good.replace('B.v ', 'A.v '), self.good.replace(str(self.obj), 'A.vo'),
                     self.good.replace(str(self.obj), ''), self.good.replace(':', '')):
            with self.subTest(text=text), self.assertRaises(RuntimeError):
                check(text)

    def test_monitor(self):
        argv = ['python', '-B', '-u', monitor.DRIVER, '--origin', 'old', '--pin', 'a'*64,
                '--name', 'B', '--build', 'trial']
        self.assertEqual(monitor._execution(argv).RESULT, {monitor.DRIVER: 'focus.json'})
        for request in (argv[:-2], argv+argv[-2:], argv[:3]+['other']+argv[4:],
                        argv[:4]+['--name=other']+argv[4:], argv[:4]+argv[6:8]+argv[6:]):
            with self.assertRaises(ValueError):
                monitor._execution(request)


if __name__ == '__main__':
    unittest.main()
