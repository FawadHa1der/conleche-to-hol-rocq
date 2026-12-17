"""Regressions for recomputing the standalone traversals after merging imports."""
from copy import deepcopy
import unittest

from compare import check_subset


def graph(targets, order):
    deps = {'A': [], 'B': [], 'T': ['B', 'A'], 'W': ['A']}
    return dict(targets=targets, order=list(order), modules={
        k: dict(path=k + '.v', sha256=k*64, imports=deps[k]) for k in order})


class Traversal(unittest.TestCase):
    def setUp(self):
        self.x64 = graph(['T'], 'BAT')
        self.both = graph(['W', 'T'], 'AWBT')

    def test_shared_import_can_move_on_first_visit(self):
        with self.assertRaisesRegex(RuntimeError, 'changed order'):
            check_subset(self.x64, self.both)
        check_subset(self.x64, self.both, standalone=True)
        check_subset(graph(['W'], 'AW'), self.both)

    def test_wrong_source_or_edge(self):
        for changes in (dict(sha256='f'*64), dict(path='wrong.v'), dict(imports=['A', 'B']),
                        dict(imports=['B']), dict(imports=['B', 'A', 'W'])):
            altered = deepcopy(self.both)
            altered['modules']['T'].update(changes)
            with self.subTest(changes=changes), self.assertRaises(RuntimeError):
                check_subset(self.x64, altered, standalone=True)

    def test_original_order_must_reconstruct(self):
        with self.assertRaisesRegex(RuntimeError, 'reconstructed'):
            check_subset(graph(['T'], 'ABT'), self.both, standalone=True)

    def test_all_roots_required_in_order(self):
        for labels in (['T', 'W'], ['T'], ['W'], ['W', 'T', 'T']):
            with self.subTest(labels=labels), self.assertRaisesRegex(RuntimeError, 'targets'):
                check_subset(self.both, dict(self.both, targets=labels), standalone=True)

    def test_no_unreachable_extras(self):
        with self.assertRaisesRegex(RuntimeError, 'closure'):
            check_subset(graph(['T'], 'AWBT'), self.both, standalone=True)


if __name__ == '__main__':
    unittest.main()
