#!/usr/bin/env python3
"""Negative acceptance-parser tests; no compiler or HOL execution."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from rebuild_hol_foundation import CORE_MARKER, EXPORT_MARKER, audit_log

EXPECTED = [{"name": f"fixture.T{i}", "conclusion_hex": "43"} for i in range(416)]


def fixture():
    lines = [CORE_MARKER] + [f"[NATIVE FOUNDATION EXPORT] {x['name']} 43" for x in EXPECTED]
    lines += [EXPORT_MARKER]
    lines += [f"CLOUD_FOUNDATION_CLOSED\t{x['name']}\t0\t0" for x in EXPECTED]
    for kind, count in (("AXIOM", 3), ("DEFINITION", 115), ("REWRITE", 34)):
        lines += [f"CLOUD_FOUNDATION_TERM\t{kind}\t{i}\t0\t0\t43" for i in range(count)]
    return "\n".join(lines + ["CLOUD_FOUNDATION_TYPE\t0\t62\t0", "CLOUD_FOUNDATION_CONSTANT\t0\t54\t43",
                               "CLOUD_FOUNDATION_PASS exports=416 axioms=3 definitions=115 rewrites=34 new_definitions=3"])


class FoundationTests(unittest.TestCase):
    def test_complete_fixture_observes_definition_delta(self):
        self.assertEqual(audit_log(fixture(), EXPECTED)["new_definitions_observed"], 3)

    def test_rejects_changed_conclusion_or_name(self):
        for text in (fixture().replace("[NATIVE FOUNDATION EXPORT] fixture.T0 43", "[NATIVE FOUNDATION EXPORT] fixture.T0 44"),
                     fixture().replace("[NATIVE FOUNDATION EXPORT] fixture.T0", "[NATIVE FOUNDATION EXPORT] fixture.T1")):
            with self.assertRaises(ValueError):
                audit_log(text, EXPECTED)

    def test_rejects_missing_duplicate_and_reordered_exports(self):
        row = "[NATIVE FOUNDATION EXPORT] fixture.T0 43"
        for replacement in ("", row + "\n" + row):
            with self.assertRaises(ValueError):
                audit_log(fixture().replace(row, replacement), EXPECTED)
        with self.assertRaises(ValueError):
            audit_log(fixture(), list(reversed(EXPECTED)))

    def test_rejects_open_export_or_state(self):
        for text in (fixture().replace("CLOSED\tfixture.T0\t0\t0", "CLOSED\tfixture.T0\t0\t1"),
                     fixture().replace("TERM\tAXIOM\t0\t0", "TERM\tAXIOM\t0\t1")):
            with self.assertRaises(ValueError):
                audit_log(text, EXPECTED)

    def test_rejects_count_or_registry_changes(self):
        for text in (fixture().replace("new_definitions=3", "new_definitions=4"),
                     fixture().replace("CLOUD_FOUNDATION_TERM\tDEFINITION\t114\t0\t0\t43", ""),
                     fixture().replace("CLOUD_FOUNDATION_TYPE\t0\t62\t0", "")):
            with self.assertRaises(ValueError):
                audit_log(text, EXPECTED)

    def test_rejects_runtime_error_and_markers(self):
        for text in (fixture().replace(CORE_MARKER, ""), fixture().replace(CORE_MARKER, "").replace(EXPORT_MARKER, CORE_MARKER + "\n" + EXPORT_MARKER),
                     fixture().replace(EXPORT_MARKER, ""), fixture().replace(EXPORT_MARKER, EXPORT_MARKER + "\n" + EXPORT_MARKER),
                     fixture().replace(EXPORT_MARKER, "Exception: failure\n" + EXPORT_MARKER), fixture() + "\ntrailing"):
            with self.assertRaises(ValueError):
                audit_log(text, EXPECTED)


if __name__ == "__main__":
    unittest.main()
