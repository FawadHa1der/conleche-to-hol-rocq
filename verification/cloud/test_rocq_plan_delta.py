"""A plan delta must reproduce the dependency planner's exact bytes."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from rocq_dependencies import plan
from rocq_plan_delta import digest, encode, main, pack, unpack


class DeltaTest(unittest.TestCase):
    def setUp(self):
        root = TemporaryDirectory()
        self.addCleanup(root.cleanup)
        self.root = Path(root.name)
        sources = self.root / 'rocq'
        sources.mkdir()
        for name in ('A', 'B', 'Unused'):
            (sources / f'{name}.v').write_text('Check Type.')
        self.base = encode(plan(['Unused', 'A', 'B'], self.root))
        (sources / 'A.v').write_text('From ConLeche Require Import B.')
        (sources / 'New.v').write_text('From ConLeche Require Import A B.')
        current = plan(['New', 'A'], self.root)
        self.plan = encode(current)
        self.pins = encode({n: e['sha256'] for n, e in current['modules'].items()})
        self.delta = pack(self.base, self.plan, self.pins)

    def test_modified_added_removed_reordered_and_shared(self):
        self.assertEqual(set(self.delta['changed']), {'New', 'A'})
        self.assertEqual(json.loads(self.plan)['order'], ['B', 'A', 'New'])
        self.assertEqual(unpack(self.base, self.delta), (self.plan, self.pins))

    def test_reject_rewritten_base_or_output(self):
        with self.assertRaises(ValueError):
            unpack(self.base + b' ', self.delta)
        for field in ('plan_sha256', 'pins_sha256', 'schema', 'proof_acceptance', 'full_port_complete'):
            with self.subTest(field=field), self.assertRaises(ValueError):
                unpack(self.base, {**self.delta, field: 'unexpected'})

    def test_reject_pin_or_import_change(self):
        for field, value in [('sha256', '0' * 64), ('imports', ['A'])]:
            delta = json.loads(encode(self.delta))
            delta['changed']['New'][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                unpack(self.base, delta)

    def test_reject_cycle_or_unreachable_change(self):
        self.delta['changed']['A']['imports'] = ['New']
        with self.assertRaisesRegex(RuntimeError, 'non-topological'):
            unpack(self.base, self.delta)
        self.delta['targets'] = ['B']
        with self.assertRaisesRegex(ValueError, 'outside selection'):
            unpack(self.base, self.delta)

    def test_reject_noncanonical_or_claimed_inputs(self):
        for candidate in (self.plan + b' ', encode({**json.loads(self.plan), 'proof_acceptance': True})):
            with self.assertRaises(ValueError):
                pack(self.base, candidate, self.pins)
        with self.assertRaises(ValueError):
            pack(self.base, self.plan, b'{}')
        base = encode({**json.loads(self.base), 'full_port_complete': True})
        with self.assertRaises(ValueError):
            unpack(base, {**self.delta, 'base_sha256': digest(base)})

    def test_command_recovers_exact_bytes_and_refuses_overwrite(self):
        base, delta, out = (self.root / name for name in ('base.json', 'delta.json', 'recovered'))
        base.write_bytes(self.base)
        (self.root / 'plan.json').write_bytes(self.plan)
        (self.root / 'pins.json').write_bytes(self.pins)
        for action, directory in [('pack', self.root), ('unpack', out)]:
            with patch('sys.argv', ['tool', action, str(base), str(directory), str(delta)]):
                main()
                with self.assertRaises(FileExistsError):
                    main()
        self.assertEqual((out / 'plan.json').read_bytes(), self.plan)
        self.assertEqual((out / 'pins.json').read_bytes(), self.pins)

    def test_shared_delta_preserves_byte_identity_and_rejects_corruption(self):
        sources = self.root / 'rocq'
        (sources / 'End.v').write_text('From ConLeche Require Import New.')
        target = plan(['End'], self.root)
        data = encode(target)
        pins = encode({n: e['sha256'] for n, e in target['modules'].items()})
        base, via, leaf, out = (self.root / n for n in ('base', 'via', 'leaf', 'out'))
        base.write_bytes(self.base)
        via.write_bytes(encode(self.delta))
        (self.root / 'plan.json').write_bytes(data)
        (self.root / 'pins.json').write_bytes(pins)
        def run(action, directory):
            with patch('sys.argv', ['tool', action, str(base), str(directory),
                                    str(leaf), '--via', str(via)]):
                main()
        run('pack', self.root)
        record = json.loads(leaf.read_bytes())
        self.assertEqual(set(record['changed']), {'End'})
        self.assertEqual(record['base_sha256'], digest(self.plan))
        for key in ('pins_sha256', 'plan_sha256', 'base_sha256'):
            via.write_bytes(encode({**self.delta, key: 'a' * 64}))
            with self.subTest(key=key), self.assertRaises(ValueError):
                run('unpack', out)
            self.assertFalse(out.exists())
        via.write_bytes(encode(self.delta))
        leaf.write_bytes(encode({**record, 'pins_sha256': '0' * 64}))
        with self.assertRaises(ValueError):
            run('unpack', out)
        self.assertFalse(out.exists())
        leaf.write_bytes(encode(record))
        run('unpack', out)
        self.assertEqual((out / 'plan.json').read_bytes(), data)
        self.assertEqual((out / 'pins.json').read_bytes(), pins)
        with self.assertRaises(FileExistsError):
            run('unpack', out)


if __name__ == '__main__':
    unittest.main()
