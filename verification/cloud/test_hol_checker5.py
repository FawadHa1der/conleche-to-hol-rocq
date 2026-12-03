#!/usr/bin/env python3
"""Synthetic checker5 acceptance failures; no compiler or HOL execution."""
import hashlib
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from rebuild_hol_checker5 import AUDITOR_SHA, PRESTATE_SHA, audit_log, checker5_recipe
from test_hol_foundation import EXPECTED as FOUNDATION_EXPECTED, fixture as foundation_fixture

EXPECTED = [{"name": f"fixture.K{i}", "conclusion_hex": "43"} for i in range(40)]


def fixture():
    lines = [foundation_fixture()]
    for row in EXPECTED:
        lines += [f"[CLOUD CHECKER5 EXPORT] {row['name']} 43", f"CLOUD_CHECKER5_CLOSED\t{row['name']}\t0\t0"]
    for kind, count in (("AXIOM", 3), ("DEFINITION", 117), ("REWRITE", 34)):
        lines += [f"CLOUD_CHECKER5_TERM\t{kind}\t{i}\t0\t0\t43" for i in range(count)]
    return "\n".join(lines + ["CLOUD_CHECKER5_TYPE\t0\t62\t0", "CLOUD_CHECKER5_CONSTANT\t0\t54\t43",
                               "CLOUD_CHECKER5_PASS exports=40 axioms=3 definitions=117 rewrites=34 new_definitions=2"])


class Checker5Tests(unittest.TestCase):
    def check(self, text):
        return audit_log(text, EXPECTED, FOUNDATION_EXPECTED)

    def test_complete_fixture_measures_delta(self):
        self.assertEqual(self.check(fixture())["new_definitions_observed"], 2)

    def test_missing_repeated_or_trailing_markers(self):
        marker = fixture().splitlines()[-1]
        for text in (fixture().replace(marker, ""), fixture() + "\n" + marker, fixture() + "\ntrailing"):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_embedded_foundation_required_and_phase_ordered(self):
        for text in (fixture().replace("CLOUD_FOUNDATION_PASS", "MISSING_FOUNDATION_PASS"),
                     "[CLOUD CHECKER5 EXPORT] unexpected 43\n" + fixture()):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_exact_export_terms_order_and_unique_names(self):
        row = "[CLOUD CHECKER5 EXPORT] fixture.K0 43"
        for replacement in ("", row + "\n" + row, row.replace("K0", "K1"), row.replace(" 43", " 44")):
            with self.assertRaises(ValueError):
                self.check(fixture().replace(row, replacement))

    def test_open_exports_and_state_rejected(self):
        for text in (fixture().replace("CLOUD_CHECKER5_CLOSED\tfixture.K0\t0\t0", "CLOUD_CHECKER5_CLOSED\tfixture.K0\t1\t0"),
                     fixture().replace("CLOUD_CHECKER5_CLOSED\tfixture.K0\t0\t0", "CLOUD_CHECKER5_CLOSED\tfixture.K0\t0\t1"),
                     fixture().replace("CLOUD_CHECKER5_TERM\tAXIOM\t0\t0", "CLOUD_CHECKER5_TERM\tAXIOM\t0\t1")):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_prior_axioms_rewrites_and_definition_tail_preserved(self):
        for kind, index in (("AXIOM", 0), ("REWRITE", 0), ("DEFINITION", 2)):
            row = f"CLOUD_CHECKER5_TERM\t{kind}\t{index}\t0\t0\t43"
            with self.assertRaises(ValueError):
                self.check(fixture().replace(row, row[:-2] + "44"))

    def test_delta_and_registry_changes_rejected(self):
        for text in (fixture().replace("new_definitions=2", "new_definitions=3"),
                     fixture().replace("CLOUD_CHECKER5_TYPE\t0\t62\t0", "CLOUD_CHECKER5_TYPE\t0\t63\t0"),
                     fixture().replace("CLOUD_CHECKER5_CONSTANT\t0\t54\t43", "CLOUD_CHECKER5_CONSTANT\t0\t54\t44")):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_missing_state_or_errors_rejected(self):
        row = "CLOUD_CHECKER5_TERM\tDEFINITION\t116\t0\t0\t43"
        for text in (fixture().replace(row, ""), fixture().replace(row, "Exception: failure\n" + row)):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_auditor_pins_and_uppercase_hol_preprocessing(self):
        cloud = Path(__file__).parent
        for name, expected in (("checker5_prestate.ml", PRESTATE_SHA), ("checker5_ledger.ml", AUDITOR_SHA)):
            self.assertEqual(hashlib.sha256((cloud / name).read_bytes()).hexdigest(), expected)
        prefix = Path("/selected-prefix")
        recipe = checker5_recipe(prefix, Path("/core"), Path("/foundation"), Path("/build"),
                                 {"stdlib": "/selected-prefix/lib/ocaml", "package_dirs": {"zarith": "/selected-prefix/lib/zarith", "camlp5": "/selected-prefix/lib/camlp5"}}, ["Fixture_foundation"])
        ledger = next(r for r in recipe if r["label"] == "compile_Checker5_ledger")
        self.assertIn("-pp", ledger["command"])
        self.assertIn("pa_j.cmo", ledger["command"][ledger["command"].index("-pp") + 1])


if __name__ == "__main__":
    unittest.main()
