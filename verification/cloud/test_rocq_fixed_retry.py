"""Regression tests for provisional fixed-graph retries. No proof jobs."""
import io
import json
from pathlib import Path
import tempfile
import unittest
from contextlib import redirect_stdout
from unittest.mock import patch

import rocq_fixed_retry as retry
from rocq_dependencies import plan
from rocq_plan_delta import digest, encode, pack, unpack


class FixedRetry(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.src = self.root / 'rocq'
        self.src.mkdir()
        self.extra = self.root / 'generated'
        self.extra.mkdir()
        self.a = self.src / 'A.v'
        self.b = self.src / 'B.v'
        self.a.write_text('Check Type.')
        self.b.write_text('From ConLeche Require Import A.')
        (self.extra / 'C.v').write_text('From ConLeche Require Import A B.')
        self.targets = ['B', 'C']
        self.before, self.original_pins = self.full()
        self.a.write_text('Check Set.')

    def full(self):
        graph = plan(self.targets, root=self.root, extra_roots=[self.extra])
        return encode(graph), encode({k:v['sha256'] for k,v in graph['modules'].items()})

    def retry(self, changed=('A',), previous=None):
        data = self.before if previous is None else previous
        return retry.fixed_graph(data, digest(data), changed, self.root, [self.extra])

    def test_exact_plan_and_pins(self):
        with patch.object(retry, 'imports', wraps=retry.imports) as calls:
            updated = self.retry()
        calls.assert_called_once_with(self.a)
        self.assertEqual(updated, self.full())

    def test_transitive_changes_and_identical_copy(self):
        self.b.write_text('From ConLeche Require Export A. (* text *)')
        (self.extra / 'B.v').write_bytes(self.b.read_bytes())
        self.assertEqual(self.retry(['B','A']), self.full())

    def test_pinned_and_unclaimed(self):
        with self.assertRaisesRegex(ValueError, 'different original'):
            retry.fixed_graph(self.before, '0'*64, ['A'], self.root)
        with self.assertRaisesRegex(ValueError, 'canonical'):
            self.retry(previous=self.before + b' ')
        for key in ['proof_acceptance','full_port_complete']:
            with self.assertRaises(ValueError):
                self.retry(previous=encode({**json.loads(self.before), key:True}))

    def test_changed_set_must_be_exact(self):
        for edits in [[], ['A','A'], ['B'], ['A','B'], ['A','D']]:
            with self.subTest(edits=edits), self.assertRaises(ValueError):
                self.retry(edits)

    def test_new_and_removed_imports(self):
        self.b.write_text('Check Type.')
        with self.assertRaisesRegex(ValueError, 'imports changed'):
            self.retry(['A','B'])
        self.b.write_text('From ConLeche Require Import A C.')
        with self.assertRaisesRegex(ValueError, 'imports changed'):
            self.retry(['A','B'])

    def test_duplicate_missing_and_moved_source(self):
        (self.extra / 'A.v').write_text('Check nat.')
        with self.assertRaisesRegex(ValueError, 'conflicting duplicate'):
            self.retry()
        self.a.unlink()
        with self.assertRaisesRegex(ValueError, 'different source path'):
            self.retry()
        (self.extra / 'A.v').unlink()
        with self.assertRaisesRegex(ValueError, 'missing source'):
            self.retry()

    def test_changed_during_parse(self):
        def replace(path):
            path.write_text('Check True.')
            return []
        with patch.object(retry, 'imports', side_effect=replace):
            with self.assertRaisesRegex(ValueError, 'during parsing'):
                self.retry()

    def test_invalid_dependency_order(self):
        data = json.loads(self.before)
        data['order'].reverse()
        with self.assertRaisesRegex(RuntimeError, 'topological'):
            self.retry(previous=encode(data))

    def extend(self, changed=('A',)):
        return retry.replan(self.before, digest(self.before), changed, self.root,
                            [self.extra], targets=self.targets)

    def test_new_targets_share_dependencies_with_old_ones(self):
        self.a.write_text('Check Type.')
        (self.src / 'D.v').write_text('From ConLeche Require Import B.')
        (self.extra / 'E.v').write_text('From ConLeche Require Export C D.')
        self.targets = ['D', 'E']
        with patch.object(retry, 'imports', wraps=retry.imports) as calls:
            updated = self.extend([])
        self.assertEqual([c.args[0].stem for c in calls.call_args_list], ['D', 'E'])
        self.assertEqual(updated, self.full())

    def test_added_and_removed_edges_and_pruned_targets(self):
        self.targets = ['B']
        (self.src / 'D.v').write_text('From ConLeche Require Import A.')
        self.b.write_text('From ConLeche Require Import D.')
        self.assertEqual(self.extend(['A', 'B']), self.full())
        self.b.write_text('Check Set.')
        self.assertEqual(self.extend(['B']), self.full())
        with self.assertRaisesRegex(ValueError, 'outside selection'):
            self.extend(['A', 'B'])

    def test_reject_new_cycle_missing_and_unclaimed_edit(self):
        self.targets = ['D']
        with self.assertRaisesRegex(ValueError, 'missing source'):
            self.extend()
        (self.src / 'D.v').write_text('From ConLeche Require Import B.')
        with self.assertRaisesRegex(ValueError, 'source change set'):
            self.extend([])
        self.a.write_text('From ConLeche Require Import D.')
        with self.assertRaisesRegex(ValueError, 'cycle'):
            self.extend()

    def test_reject_empty_and_duplicate_root_sets(self):
        self.a.write_text('Check Type.')
        for self.targets in ([], ['B', 'B']):
            with self.subTest(targets=self.targets), self.assertRaises(RuntimeError):
                self.extend([])

    def test_cli_recovers_both_files_and_rejects_overwrite(self):
        base, via, out = (self.root / k for k in ['base.json','via.json','out.json'])
        base.write_bytes(self.before)
        via.write_bytes(encode(pack(self.before, self.before, self.original_pins)))
        args = ['retry', str(base), str(base), str(out), '--via', str(via),
                '--changed', 'A', '--plan-sha256', digest(self.before), '--extra-root', str(self.extra)]
        original = retry.replan
        def in_fixture(*a, **k):
            return original(*a, root=self.root, **k)
        with patch('sys.argv', args), patch.object(retry, 'replan', side_effect=in_fixture):
            with redirect_stdout(io.StringIO()):
                retry.main()
                with self.assertRaises(FileExistsError):
                    retry.main()
        self.assertEqual(unpack(self.before, json.loads(out.read_bytes())), self.full())


if __name__ == '__main__':
    unittest.main()
