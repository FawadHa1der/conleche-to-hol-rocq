"""Source-only diagnostic checks. No toolchain access."""
import unittest
from unittest.mock import patch
import focus_scan as f


class Focus(unittest.TestCase):
    def test_preview(self):
        code,pins,trial = f.prepare()
        self.assertEqual(f.digest(code), f.TRIAL)
        self.assertEqual(code.count(b' = define_type'), 8)
        self.assertEqual(code.count(b'let () = emit_pair'), 6)
        self.assertEqual(len(trial['witnesses']), 12)
        self.assertEqual(trial['witnesses'][0], 'Scan.scan_result_INDUCT')
        self.assertEqual(trial['witnesses'][-1], 'Export_c.full_pipeline_failure_RECURSION')
        self.assertFalse(any(w in code for w in [b"new_axiom",b"mk_thm"]))
        for key in f.FLAGS:
            self.assertFalse(trial[key])

    def test_scan(self):
        data,pins,trial = f.prepare()
        prefix, full = data.split(b'module Scan = struct')
        self.assertEqual(f.digest(prefix),'4316ecacd7f40d63c280a103fbec3f940ab16f5438c36576697d8f557011e1e1')
        self.assertEqual(len(trial['declarations']),134)
        self.assertEqual(len(trial['recursive']),7)
        self.assertEqual(len(trial['exports']),5)
        self.assertIn(b'SCAN_HEAD',full)
        self.assertIn(b'SCAN_REPARSE',full)
        self.assertIn(b'SCAN_COMPLETE',full)
        self.assertIn(b'SCAN_DONE',full)
        self.assertEqual(full.count(b' = prove'),5)
        self.assertEqual(full.count(b' = new_definition'),127)
        self.assertEqual(full.count(b' = new_recursive_definition'),7)
        self.assertEqual(full.count(b' = define_type'),0)

    def test_reject_lift_mutation(self):
        source = (f.src.ROOT/'hol-light/scan.ml').read_text()
        with self.assertRaises(ValueError):
            f.scan_body(source.replace('let scan_step_INDUCT','let scan_step_INDUCT_bad ='))

    def test_pinned_source(self):
        with patch.object(f,'BEGIN',f.BEGIN+' '), self.assertRaises(ValueError):
            f.prepare()

    def test_bad_trace(self):
        with self.assertRaises(ValueError):
            f.check_trace(['FS_BEGIN\tAFTER'],f.prepare()[2])

    def test_wrong_pins(self):
        with patch.dict(f.ORIGINS,{'scan':('0'*64,[])}),self.assertRaises(Exception):
            f.prepare()


if __name__ == '__main__':
    unittest.main()
