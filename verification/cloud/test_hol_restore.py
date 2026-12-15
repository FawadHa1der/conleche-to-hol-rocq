"""Read-only regression checks for the Linux knot provenance adapter."""
import json
from pathlib import Path
import re
import unittest
from unittest.mock import patch

import hol_restore as h


class Restore(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cloud = Path(h.__file__).resolve().parent
        cls.export = (cls.cloud / 'toolchain-logs/install-20261203T222302Z-tOahX6/switch.export').read_bytes()
        cls.state = h.STATE.read_bytes()
        cls.changes = h.CHANGES.read_bytes()
        cls.old = {str(k): v for k, v in h.HISTORICAL.items()}
        path = h.s2.ORIGIN / 'remaining100-result.json'
        result = json.loads(h.checked_bytes(path, 'd3a0cc9c2f831a95e78e5799b311d1cea327546d62966d8c177b2bbac6ea671b'))
        cls.entries = [result['commands'][i] for i in (103, 105)]

    def test_install_inventory_and_live_hashes(self):
        old, live = h.live_metadata(self.cloud)
        self.assertEqual(old, self.old)
        for path, value in live.items():
            self.assertEqual(value, h.sha(path))

    def test_switch_unchanged(self):
        self.assertEqual(h.old_bytes(self.export, self.export, self.changes), self.old)

    def test_switch_edit_rejected(self):
        for replacement in (self.state + b' ', self.state.replace(b'rocq-core.9.2.0', b'rocq-core.9.2.1'),
                            self.state.replace(b'  "ocaml-config.3"\n', b'', 1),
                            self.state.replace(b'roots: [', b'roots: [\n  "another.1"')):
            with self.assertRaisesRegex(ValueError, 'switch metadata'):
                h.old_bytes(self.export, replacement, self.changes)
        with self.assertRaisesRegex(ValueError, 'historical switch export'):
            h.old_bytes(self.export + b' ', self.state, self.changes)

    def test_times_only(self):
        changes = re.sub(rb'T[0-9.]+', b'T1800000000.01', self.changes)
        self.assertEqual(h.old_bytes(self.export, self.state, changes), self.old)
        for modified in (changes.replace(b'T1800000000.01', b'Tinvalid', 1),
                         changes.replace(b'F:S430', b'F:S431'),
                         changes.replace(b'lib/camlp-streams', b'lib/typo'),
                         changes + b'\n'):
            with self.assertRaisesRegex(ValueError, 'camlp-streams'):
                h.old_bytes(self.export, self.state, modified)

    def test_real_receipt_inputs(self):
        for entry, (label, expected) in zip(self.entries, h.RECEIPTS, strict=True):
            self.assertEqual((entry['label'],entry['receipt_sha256']), (label,expected))
            p = Path(entry['attempt']) / 'receipt.json'
            r = json.loads(h.checked_bytes(p, expected))
            for name,digest in self.old.items():
                self.assertEqual(r['inputs'][name],digest)
                self.assertNotIn(name,r['outputs'])
                self.assertNotIn(name,r['command'])
                self.assertNotEqual(name,r['executable']['path'])

    def test_record_scope(self):
        verify = h.historical_verifier(self.old, [])
        for bad in [self.entries[1], dict(self.entries[0],receipt_sha256='0'*64),
                    dict(self.entries[0], label='new command')]:
            with self.assertRaisesRegex(ValueError, 'historical command'):
                verify(bad, h.s2.RUNNER_SHA, {})
        with self.assertRaisesRegex(ValueError, 'initial cache'):
            verify(self.entries[0], h.s2.RUNNER_SHA, {'x': '123'})
        with self.assertRaisesRegex(ValueError, 'historical hashes'):
            h.historical_verifier(dict(self.old, other='x'), [])

    def test_cache_locality(self):
        seen, cache = [], {}
        verify = h.historical_verifier(self.old, seen)
        response = dict(inputs=self.old,outputs={},executable={'path':'/usr/bin/env'})
        with patch.object(h.s2.hol_evidence, 'verify_command', return_value=response) as fn:
            for e in self.entries:
                verify(e, h.s2.RUNNER_SHA, cache)
            self.assertEqual(fn.call_count, 2)
            with self.assertRaisesRegex(ValueError, 'historical command'):
                verify(self.entries[0], h.s2.RUNNER_SHA, cache)
        self.assertEqual(tuple(seen), h.RECEIPTS)
        self.assertEqual(cache, self.old)

    def test_noninput_refused(self):
        verify = h.historical_verifier(self.old, [])
        for changes in (dict(inputs={}), dict(outputs=self.old), dict(executable={'path':str(h.STATE)})):
            receipt = dict(inputs=self.old,outputs={},executable={'path':'/usr/bin/env'})
            receipt.update(changes)
            with patch.object(h.s2.hol_evidence, 'verify_command',return_value=receipt):
                with self.assertRaisesRegex(ValueError, 'historical metadata input'):
                    verify(self.entries[0], h.s2.RUNNER_SHA, {})


if __name__ == '__main__':
    unittest.main()
