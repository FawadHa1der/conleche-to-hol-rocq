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
        self.assertFalse(any(w in code for w in [b'new_axiom',b'new_definition',b'mk_thm']))
        for key in f.FLAGS:
            self.assertFalse(trial[key])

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
