"""Synthetic retained-context checks; no native files or operational module import."""
import hashlib
import json
from pathlib import Path
import unittest

def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + '\n').encode()

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def require(value, message):
    if not value:
        raise ValueError(message)

class Memory:
    pass

def prepared_snapshot(memory):
    require(memory.snapshot is memory.snapshot_anchor, 'snapshot replaced')
    return memory.snapshot

scope = dict(Memory=Memory, require=require, digest=digest, encode=encode,
             prepared_snapshot=prepared_snapshot)
source = Path(__file__).with_name('prepared_context_v2.py')
exec(compile(source.read_bytes(), str(source), 'exec'), scope)
seal, reuse = scope['seal_prepared_context'], scope['reuse_prepared_context']

def fixture(history_in_original=False):
    payload = b'owned fictional source bytes'
    history = {'schema': 'fictional_history', 'jobs': [1, 2]}
    history_raw = encode(history)
    buffers = {'/fiction/source': payload}
    if history_in_original:
        buffers['/fiction/history'] = history_raw
    binding = {'input_refs': {p: digest(raw) for p, raw in buffers.items()}, 'issuer': 'root'}
    memory = Memory()
    memory.pins = {**binding['input_refs'], '/fiction/history': digest(history_raw)}
    memory.buffers = {**buffers, '/fiction/history': history_raw}
    memory.snapshot = memory.snapshot_anchor = object()
    result = {'history': history, 'history_ref': {'path': '/fiction/history', 'sha256': digest(history_raw)},
              'complete_input_refs': dict(memory.pins)}
    returned = (result, memory, {}, {}, {}, {}, {})
    return binding, buffers, returned

class Tests(unittest.TestCase):
    def test_exact_tuple_and_one_owner_reused(self):
        binding, buffers, returned = fixture()
        owner = object()
        returned[1].provider_owner = owner
        self.assertIs(seal(binding, buffers, returned), returned)
        self.assertIs(reuse(binding, buffers, returned), returned)
        self.assertIs(returned[1].provider_owner, owner)

    def test_already_physical_history(self):
        binding, buffers, returned = fixture(True)
        seal(binding, buffers, returned)
        self.assertIs(reuse(binding, buffers, returned), returned)

    def test_equal_replacement_tuple_refused(self):
        binding, buffers, returned = fixture()
        seal(binding, buffers, returned)
        with self.assertRaisesRegex(ValueError, 'original sealed'):
            reuse(binding, buffers, tuple(list(returned)))

    def test_binding_copy_refused(self):
        binding, buffers, returned = fixture()
        seal(binding, buffers, returned)
        with self.assertRaisesRegex(ValueError, 'another binding'):
            reuse(dict(binding), buffers, returned)

    def test_buffer_map_copy_refused(self):
        binding, buffers, returned = fixture()
        seal(binding, buffers, returned)
        with self.assertRaisesRegex(ValueError, 'another binding'):
            reuse(binding, dict(buffers), returned)

    def test_changed_binding_refused(self):
        binding, buffers, returned = fixture()
        seal(binding, buffers, returned)
        binding['issuer'] = 'changed'
        with self.assertRaisesRegex(ValueError, 'binding changed'):
            reuse(binding, buffers, returned)

    def test_changed_result_refused(self):
        binding, buffers, returned = fixture()
        seal(binding, buffers, returned)
        returned[0]['history']['jobs'].append(3)
        with self.assertRaisesRegex(ValueError, 'result changed'):
            reuse(binding, buffers, returned)

    def test_equal_but_reallocated_bytes_refused(self):
        binding, buffers, returned = fixture()
        seal(binding, buffers, returned)
        buffers['/fiction/source'] = bytes(bytearray(buffers['/fiction/source']))
        self.assertEqual(buffers['/fiction/source'], returned[1].buffers['/fiction/source'])
        self.assertIsNot(buffers['/fiction/source'], returned[1].buffers['/fiction/source'])
        with self.assertRaisesRegex(ValueError, 'byte object changed'):
            reuse(binding, buffers, returned)

    def test_replaced_snapshot_refused(self):
        binding, buffers, returned = fixture()
        seal(binding, buffers, returned)
        returned[1].snapshot = object()
        with self.assertRaisesRegex(ValueError, 'snapshot replaced'):
            reuse(binding, buffers, returned)

    def test_mutated_memory_pins_refused(self):
        binding, buffers, returned = fixture()
        seal(binding, buffers, returned)
        returned[1].pins['/fiction/extra'] = 'f' * 64
        with self.assertRaisesRegex(ValueError, 'physical map changed'):
            reuse(binding, buffers, returned)

    def test_history_buffer_corruption_refused(self):
        binding, buffers, returned = fixture()
        seal(binding, buffers, returned)
        returned[1].buffers['/fiction/history'] = b'corrupted'
        with self.assertRaisesRegex(ValueError, 'original sealed byte object changed'):
            reuse(binding, buffers, returned)

    def test_both_equal_reallocated_maps_refused(self):
        binding, buffers, returned = fixture()
        seal(binding, buffers, returned)
        replacement = bytes(bytearray(buffers['/fiction/source']))
        self.assertEqual(replacement, buffers['/fiction/source'])
        self.assertIsNot(replacement, buffers['/fiction/source'])
        buffers['/fiction/source'] = replacement
        returned[1].buffers['/fiction/source'] = replacement
        with self.assertRaisesRegex(ValueError, 'original sealed byte object changed'):
            reuse(binding, buffers, returned)

    def test_resealing_refused(self):
        binding, buffers, returned = fixture()
        seal(binding, buffers, returned)
        with self.assertRaisesRegex(ValueError, 'cannot be resealed'):
            seal(binding, buffers, returned)

if __name__ == '__main__':
    unittest.main(verbosity=2)
