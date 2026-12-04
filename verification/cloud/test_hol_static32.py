#!/usr/bin/env python3
"""Synthetic static32 phase/state/statement acceptance tests; no HOL execution."""
import hashlib
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from rebuild_hol_static32 import AUDIT_MARKER, AUDITOR_SHA, PRESTATE_SHA, audit_log
import rebuild_hol_static32 as checked
from test_hol_checked_parts4_v2 import EXPECTED as FOUR_EXPECTED, PREVIOUS as PRIOR56, fixture as four_fixture

PREVIOUS = checked.four.audit_log(four_fixture(), FOUR_EXPECTED, PRIOR56)

EXPECTED = [{"name": f"fixture.F{i}", "conclusion_hex": "43"} for i in range(137)]


def fixture():
    lines = [four_fixture()]
    lines += [f"[NATIVE STATIC32 EXPORT] {r['name']} 43" for r in EXPECTED]
    lines += [AUDIT_MARKER]
    lines += [f"CLOUD_STATIC32_CLOSED\t{r['name']}\t0\t0" for r in EXPECTED]
    for kind, count in (("AXIOM", 3), ("DEFINITION", 151), ("REWRITE", 34)):
        lines += [f"CLOUD_STATIC32_TERM\t{kind}\t{i}\t0\t0\t43" for i in range(count)]
    return "\n".join(lines + ["CLOUD_STATIC32_TYPE\t0\t62\t0", "CLOUD_STATIC32_CONSTANT\t0\t54\t43",
                               "CLOUD_STATIC32_PASS exports=137 axioms=3 definitions=151 rewrites=34 new_definitions=5"])


class Static32Tests(unittest.TestCase):
    def check(self, text):
        return audit_log(text, EXPECTED, PREVIOUS)

    def test_complete_fixture_measures_delta(self):
        self.assertEqual(self.check(fixture())["new_definitions_observed"], 5)

    def test_missing_duplicate_and_reordered_markers(self):
        end = fixture().splitlines()[-1]
        for text in (fixture().replace(AUDIT_MARKER, ""), fixture().replace(AUDIT_MARKER, AUDIT_MARKER + "\n" + AUDIT_MARKER),
                     fixture().replace(end, ""), fixture() + "\n" + end,
                     fixture().replace(AUDIT_MARKER, "").replace("[NATIVE STATIC32 EXPORT] fixture.F0 43", AUDIT_MARKER + "\n[NATIVE STATIC32 EXPORT] fixture.F0 43")):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_embedded_checked_parts4_required_and_phase_order(self):
        for text in (fixture().replace("CLOUD_CHECKED_PARTS4_PASS", "MISSING_CHECKED_PARTS4_PASS"),
                     "[NATIVE STATIC32 EXPORT] unexpected 43\n" + fixture()):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_exact_exports_and_closedness(self):
        row = "[NATIVE STATIC32 EXPORT] fixture.F0 43"
        for text in (fixture().replace(row, row.replace(" 43", " 44")), fixture().replace(row, row.replace("F0", "F1")),
                     fixture().replace("CLOUD_STATIC32_CLOSED\tfixture.F0\t0\t0", "CLOUD_STATIC32_CLOSED\tfixture.F0\t0\t1"),
                     fixture().replace("CLOUD_STATIC32_CLOSED\tfixture.F0\t0\t0", "CLOUD_STATIC32_CLOSED\tfixture.F0\t1\t0")):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_preserves_axioms_rewrites_and_definition_tail(self):
        for kind, index in (("AXIOM", 0), ("REWRITE", 0), ("DEFINITION", 5)):
            row = f"CLOUD_STATIC32_TERM\t{kind}\t{index}\t0\t0\t43"
            with self.assertRaises(ValueError):
                self.check(fixture().replace(row, row[:-2] + "44"))

    def test_state_hypotheses_missing_rows_delta_and_registries(self):
        for text in (fixture().replace("CLOUD_STATIC32_TERM\tAXIOM\t0\t0", "CLOUD_STATIC32_TERM\tAXIOM\t0\t1"),
                     fixture().replace("CLOUD_STATIC32_TERM\tDEFINITION\t150\t0\t0\t43", ""),
                     fixture().replace("new_definitions=5", "new_definitions=6"),
                     fixture().replace("CLOUD_STATIC32_CONSTANT\t0\t54\t43", "CLOUD_STATIC32_CONSTANT\t0\t54\t44")):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_error_and_trailing_output_rejected(self):
        for text in (fixture() + "\ntrailing", fixture().replace(AUDIT_MARKER, "Exception: failure\n" + AUDIT_MARKER)):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_auditor_source_pins(self):
        for name, expected in (("static32_prestate.ml", PRESTATE_SHA), ("static32_ledger.ml", AUDITOR_SHA)):
            self.assertEqual(hashlib.sha256((Path(__file__).parent / name).read_bytes()).hexdigest(), expected)

    def test_invalid_registry_and_term_encodings(self):
        for text in (fixture().replace("CLOUD_STATIC32_TYPE\t0\t62\t0", "CLOUD_STATIC32_TYPE\t0\t6\t0"),
                     fixture().replace("CLOUD_STATIC32_TYPE\t0\t62\t0", "CLOUD_STATIC32_TYPE\t0\t62\t-1"),
                     fixture().replace("CLOUD_STATIC32_TERM\tDEFINITION\t0\t0\t0\t43", "CLOUD_STATIC32_TERM\tDEFINITION\t0\t0\t-1\t43"),
                     fixture().replace("CLOUD_STATIC32_TERM\tDEFINITION\t0\t0\t0\t43", "CLOUD_STATIC32_TERM\tDEFINITION\t0\t0\t0\txx")):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_actual_identity_still_requires_full_predecessor_review(self):
        args = tuple(Path("/fixture") / str(i) for i in range(10))
        pins = [checked.CHECKED_PARTS4_RESULT_SHA, checked.CHECKED_PARTS4_LEDGER_SHA,
                checked.PREDECESSOR_REVIEW_SHA, checked.PREDECESSOR_ACTUAL_REVIEW_SHA]
        with patch.object(checked.linux_job, "sha", side_effect=pins), \
             patch.object(checked.four_review, "verify_checked_parts4_result", side_effect=ValueError("forged receipt")) as full_review:
            with self.assertRaisesRegex(ValueError, "forged receipt"):
                checked.verify_predecessor(*args)
            full_review.assert_called_once_with(*args)

    def test_wrong_identity_or_timing_link_refused(self):
        args = tuple(Path("/fixture") / str(i) for i in range(10))
        with patch.object(checked.linux_job, "sha", return_value="0" * 64), \
             patch.object(checked.four_review, "verify_checked_parts4_result") as full_review:
            with self.assertRaisesRegex(ValueError, "predecessor identity"):
                checked.verify_predecessor(*args)
            full_review.assert_not_called()
        pins = [checked.CHECKED_PARTS4_RESULT_SHA, checked.CHECKED_PARTS4_LEDGER_SHA,
                checked.PREDECESSOR_REVIEW_SHA, checked.PREDECESSOR_ACTUAL_REVIEW_SHA]
        result = {"commands": [{"receipt_sha256": "0" * 64}]}
        with patch.object(checked.linux_job, "sha", side_effect=pins), \
             patch.object(checked.four_review, "verify_checked_parts4_result", return_value=(result, {}, [])):
            with self.assertRaisesRegex(ValueError, "timing receipt"):
                checked.verify_predecessor(*args)

    def test_same_process_predecessor_must_match_complete_ledger(self):
        changed = dict(PREVIOUS)
        changed["new_definitions_observed"] += 1
        with self.assertRaisesRegex(ValueError, "same-process checked_parts4"):
            audit_log(fixture(), EXPECTED, changed)

    def test_exact_sources_reconstructed_scopes_and_old_link_prefix(self):
        cloud = Path(__file__).resolve().parent
        prior_contract, units, sources, expected, provenance, scopes = checked.source_contract(cloud)
        self.assertEqual((len(units), len(sources), len(expected)), (32, 35, 137))
        prefix, core, foundation, checker, base32, base64, relational11, table21, checked56, prior, build = [
            Path("/fixture") / name for name in ("prefix", "core", "foundation", "checker", "base32", "base64", "relational11", "table21", "checked56", "checked4", "new")]
        core_result = {"stdlib": str(prefix / "lib/ocaml"), "package_dirs": {
            "zarith": str(prefix / "lib/zarith"), "camlp5": str(prefix / "lib/camlp5")}}
        recipe = checked.static32_recipe(prefix, core, foundation, checker, base32, base64,
            relational11, table21, checked56, prior, build, core_result, prior_contract, units, scopes)
        self.assertEqual(len(recipe), 38)
        self.assertEqual([row["label"] for row in recipe], ["compile_Static32_prestate"] +
            ["compile_" + unit for unit in units] + ["compile_Native_static32_export_audit", "compile_Static32_ledger", "link", "objinfo", "static32_replay"])
        checked_contract, four_units, _, _, _, four_scopes = prior_contract
        catalog, rel_units, table_units, _, checked_units, _, _, _, _ = checked_contract
        available = set(catalog["load_order"][:118] + rel_units + table_units + checked_units + four_units) | {"Hol_loader", "Hol_fast"}
        for unit, row in zip(units, recipe[1:33]):
            command = row["command"]
            self.assertEqual([command[i + 1] for i, value in enumerate(command) if value == "-open"], scopes[unit])
            self.assertIn("-pp", command)
            original = catalog["load_order"][22:catalog["load_order"].index(unit)]
            self.assertEqual(scopes[unit], ["Hol_loader", "Hol_fast", "Con_leche"] + [opened for opened in original if opened in available])
            self.assertTrue(set(scopes[unit]) <= available)
            available.add(unit)
        old_recipe = checked.four.checked_parts4_recipe(prefix, core, foundation, checker, base32,
            base64, relational11, table21, checked56, prior, core_result, checked_contract, four_units, four_scopes)
        old_link = next(row["command"] for row in old_recipe if row["label"] == "link")
        new_link = next(row["command"] for row in recipe if row["label"] == "link")
        old_objects = old_link[old_link.index("zarith.cma") + 1:-2]
        new_objects = new_link[new_link.index("zarith.cma") + 1:-2]
        self.assertEqual(new_objects, old_objects + [str(build / "static32_prestate.cmo")] +
            [str(build / (unit.lower() + ".cmo")) for unit in units] +
            [str(build / "native_static32_export_audit.cmo"), str(build / "static32_ledger.cmo")])
        self.assertEqual(recipe[-1]["seconds"], 840)


if __name__ == "__main__":
    unittest.main()

