#!/usr/bin/env python3
"""Synthetic base32 phase/state/statement acceptance tests; no HOL execution."""
import hashlib
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from rebuild_hol_base32 import AUDIT_MARKER, AUDITOR_SHA, PRESTATE_SHA, audit_log
from test_hol_checker5 import EXPECTED as CHECKER_EXPECTED, FOUNDATION_EXPECTED, fixture as checker_fixture

EXPECTED = [{"name": f"fixture.B{i}", "conclusion_hex": "43"} for i in range(440)]


def fixture():
    lines = [checker_fixture()]
    lines += [f"[NATIVE BASE32 EXPORT] {r['name']} 43" for r in EXPECTED]
    lines += [AUDIT_MARKER]
    lines += [f"CLOUD_BASE32_CLOSED\t{r['name']}\t0\t0" for r in EXPECTED]
    for kind, count in (("AXIOM", 3), ("DEFINITION", 120), ("REWRITE", 34)):
        lines += [f"CLOUD_BASE32_TERM\t{kind}\t{i}\t0\t0\t43" for i in range(count)]
    return "\n".join(lines + ["CLOUD_BASE32_TYPE\t0\t62\t0", "CLOUD_BASE32_CONSTANT\t0\t54\t43",
                               "CLOUD_BASE32_PASS exports=440 axioms=3 definitions=120 rewrites=34 new_definitions=3"])


class Base32Tests(unittest.TestCase):
    def check(self, text):
        return audit_log(text, EXPECTED, CHECKER_EXPECTED, FOUNDATION_EXPECTED)

    def test_complete_fixture_measures_delta(self):
        self.assertEqual(self.check(fixture())["new_definitions_observed"], 3)

    def test_missing_duplicate_and_reordered_markers(self):
        end = fixture().splitlines()[-1]
        for text in (fixture().replace(AUDIT_MARKER, ""), fixture().replace(AUDIT_MARKER, AUDIT_MARKER + "\n" + AUDIT_MARKER),
                     fixture().replace(end, ""), fixture() + "\n" + end,
                     fixture().replace(AUDIT_MARKER, "").replace("[NATIVE BASE32 EXPORT] fixture.B0 43", AUDIT_MARKER + "\n[NATIVE BASE32 EXPORT] fixture.B0 43")):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_embedded_checker_required_and_phase_order(self):
        for text in (fixture().replace("CLOUD_CHECKER5_PASS", "MISSING_CHECKER_PASS"),
                     "[NATIVE BASE32 EXPORT] unexpected 43\n" + fixture()):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_exact_exports_and_closedness(self):
        row = "[NATIVE BASE32 EXPORT] fixture.B0 43"
        for text in (fixture().replace(row, row.replace(" 43", " 44")), fixture().replace(row, row.replace("B0", "B1")),
                     fixture().replace("CLOUD_BASE32_CLOSED\tfixture.B0\t0\t0", "CLOUD_BASE32_CLOSED\tfixture.B0\t0\t1"),
                     fixture().replace("CLOUD_BASE32_CLOSED\tfixture.B0\t0\t0", "CLOUD_BASE32_CLOSED\tfixture.B0\t1\t0")):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_preserves_axioms_rewrites_and_definition_tail(self):
        for kind, index in (("AXIOM", 0), ("REWRITE", 0), ("DEFINITION", 3)):
            row = f"CLOUD_BASE32_TERM\t{kind}\t{index}\t0\t0\t43"
            with self.assertRaises(ValueError):
                self.check(fixture().replace(row, row[:-2] + "44"))

    def test_state_hypotheses_missing_rows_delta_and_registries(self):
        for text in (fixture().replace("CLOUD_BASE32_TERM\tAXIOM\t0\t0", "CLOUD_BASE32_TERM\tAXIOM\t0\t1"),
                     fixture().replace("CLOUD_BASE32_TERM\tDEFINITION\t119\t0\t0\t43", ""),
                     fixture().replace("new_definitions=3", "new_definitions=4"),
                     fixture().replace("CLOUD_BASE32_CONSTANT\t0\t54\t43", "CLOUD_BASE32_CONSTANT\t0\t54\t44")):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_error_and_trailing_output_rejected(self):
        for text in (fixture() + "\ntrailing", fixture().replace(AUDIT_MARKER, "Exception: failure\n" + AUDIT_MARKER)):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_auditor_source_pins(self):
        for name, expected in (("base32_prestate.ml", PRESTATE_SHA), ("base32_ledger.ml", AUDITOR_SHA)):
            self.assertEqual(hashlib.sha256((Path(__file__).parent / name).read_bytes()).hexdigest(), expected)


if __name__ == "__main__":
    unittest.main()
