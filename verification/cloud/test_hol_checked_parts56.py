#!/usr/bin/env python3
"""Synthetic checked_parts56 phase/state/statement acceptance tests; no HOL execution."""
import hashlib
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from rebuild_hol_checked_parts56 import AUDIT_MARKER, AUDITOR_SHA, PRESTATE_SHA, audit_log
import rebuild_hol_checked_parts56 as checked
from test_hol_table21 import EXPECTED as TABLE_EXPECTED, PREVIOUS as PRIOR_RELATIONAL, fixture as table_fixture

PREVIOUS = checked.table.audit_log(table_fixture(), TABLE_EXPECTED, PRIOR_RELATIONAL)

EXPECTED = [{"name": f"fixture.F{i}", "conclusion_hex": "43"} for i in range(250)]


def fixture():
    lines = [table_fixture()]
    lines += [f"[NATIVE CHECKED PARTS56 EXPORT] {r['name']} 43" for r in EXPECTED]
    lines += [AUDIT_MARKER]
    lines += [f"CLOUD_CHECKED_PARTS56_CLOSED\t{r['name']}\t0\t0" for r in EXPECTED]
    for kind, count in (("AXIOM", 3), ("DEFINITION", 140), ("REWRITE", 34)):
        lines += [f"CLOUD_CHECKED_PARTS56_TERM\t{kind}\t{i}\t0\t0\t43" for i in range(count)]
    return "\n".join(lines + ["CLOUD_CHECKED_PARTS56_TYPE\t0\t62\t0", "CLOUD_CHECKED_PARTS56_CONSTANT\t0\t54\t43",
                               "CLOUD_CHECKED_PARTS56_PASS exports=250 axioms=3 definitions=140 rewrites=34 new_definitions=6"])


class CheckedParts56Tests(unittest.TestCase):
    def check(self, text):
        return audit_log(text, EXPECTED, PREVIOUS)

    def test_complete_fixture_measures_delta(self):
        self.assertEqual(self.check(fixture())["new_definitions_observed"], 6)

    def test_missing_duplicate_and_reordered_markers(self):
        end = fixture().splitlines()[-1]
        for text in (fixture().replace(AUDIT_MARKER, ""), fixture().replace(AUDIT_MARKER, AUDIT_MARKER + "\n" + AUDIT_MARKER),
                     fixture().replace(end, ""), fixture() + "\n" + end,
                     fixture().replace(AUDIT_MARKER, "").replace("[NATIVE CHECKED PARTS56 EXPORT] fixture.F0 43", AUDIT_MARKER + "\n[NATIVE CHECKED PARTS56 EXPORT] fixture.F0 43")):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_embedded_table21_required_and_phase_order(self):
        for text in (fixture().replace("CLOUD_TABLE21_PASS", "MISSING_TABLE21_PASS"),
                     "[NATIVE CHECKED PARTS56 EXPORT] unexpected 43\n" + fixture()):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_exact_exports_and_closedness(self):
        row = "[NATIVE CHECKED PARTS56 EXPORT] fixture.F0 43"
        for text in (fixture().replace(row, row.replace(" 43", " 44")), fixture().replace(row, row.replace("F0", "F1")),
                     fixture().replace("CLOUD_CHECKED_PARTS56_CLOSED\tfixture.F0\t0\t0", "CLOUD_CHECKED_PARTS56_CLOSED\tfixture.F0\t0\t1"),
                     fixture().replace("CLOUD_CHECKED_PARTS56_CLOSED\tfixture.F0\t0\t0", "CLOUD_CHECKED_PARTS56_CLOSED\tfixture.F0\t1\t0")):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_preserves_axioms_rewrites_and_definition_tail(self):
        for kind, index in (("AXIOM", 0), ("REWRITE", 0), ("DEFINITION", 6)):
            row = f"CLOUD_CHECKED_PARTS56_TERM\t{kind}\t{index}\t0\t0\t43"
            with self.assertRaises(ValueError):
                self.check(fixture().replace(row, row[:-2] + "44"))

    def test_state_hypotheses_missing_rows_delta_and_registries(self):
        for text in (fixture().replace("CLOUD_CHECKED_PARTS56_TERM\tAXIOM\t0\t0", "CLOUD_CHECKED_PARTS56_TERM\tAXIOM\t0\t1"),
                     fixture().replace("CLOUD_CHECKED_PARTS56_TERM\tDEFINITION\t139\t0\t0\t43", ""),
                     fixture().replace("new_definitions=6", "new_definitions=7"),
                     fixture().replace("CLOUD_CHECKED_PARTS56_CONSTANT\t0\t54\t43", "CLOUD_CHECKED_PARTS56_CONSTANT\t0\t54\t44")):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_error_and_trailing_output_rejected(self):
        for text in (fixture() + "\ntrailing", fixture().replace(AUDIT_MARKER, "Exception: failure\n" + AUDIT_MARKER)):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_auditor_source_pins(self):
        for name, expected in (("checked_parts56_prestate.ml", PRESTATE_SHA), ("checked_parts56_ledger.ml", AUDITOR_SHA)):
            self.assertEqual(hashlib.sha256((Path(__file__).parent / name).read_bytes()).hexdigest(), expected)

    def test_invalid_registry_and_term_encodings(self):
        for text in (fixture().replace("CLOUD_CHECKED_PARTS56_TYPE\t0\t62\t0", "CLOUD_CHECKED_PARTS56_TYPE\t0\t6\t0"),
                     fixture().replace("CLOUD_CHECKED_PARTS56_TYPE\t0\t62\t0", "CLOUD_CHECKED_PARTS56_TYPE\t0\t62\t-1"),
                     fixture().replace("CLOUD_CHECKED_PARTS56_TERM\tDEFINITION\t0\t0\t0\t43", "CLOUD_CHECKED_PARTS56_TERM\tDEFINITION\t0\t0\t-1\t43"),
                     fixture().replace("CLOUD_CHECKED_PARTS56_TERM\tDEFINITION\t0\t0\t0\t43", "CLOUD_CHECKED_PARTS56_TERM\tDEFINITION\t0\t0\t0\txx")):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_wrong_predecessor_identity_stops_before_receipt_acceptance(self):
        with tempfile.TemporaryDirectory() as temporary:
            prior = Path(temporary)
            (prior / "table21-result.json").write_text('{"status":"forged_success"}')
            with patch.object(checked.table_review, "verify_table21_result") as full_review:
                with self.assertRaisesRegex(ValueError, "predecessor identity"):
                    checked.verify_predecessor(prior, prior, prior, prior, prior, prior, prior, prior)
                full_review.assert_not_called()

    def test_pinned_identity_still_requires_complete_predecessor_review(self):
        args = tuple(Path("/fixture") / str(i) for i in range(8))
        with patch.object(checked.linux_job, "sha", side_effect=[checked.TABLE21_RESULT_SHA, checked.TABLE21_LEDGER_SHA, checked.PREDECESSOR_REVIEW_SHA]), \
             patch.object(checked.table_review, "verify_table21_result", side_effect=ValueError("forged receipt")) as full_review:
            with self.assertRaisesRegex(ValueError, "forged receipt"):
                checked.verify_predecessor(*args)
            full_review.assert_called_once_with(*args)

    def test_same_process_predecessor_must_match_complete_ledger(self):
        changed = dict(PREVIOUS)
        changed["new_definitions_observed"] += 1
        with self.assertRaisesRegex(ValueError, "same-process table21"):
            audit_log(fixture(), EXPECTED, changed)

    def test_exact_source_contract_and_recipe_link_prefix(self):
        cloud = Path(__file__).resolve().parent
        catalog, rel_units, prior_units, prior_scopes, units, sources, expected, provenance, scopes = checked.source_contract(cloud)
        self.assertEqual((len(units), len(sources), len(expected)), (56, 59, 250))
        prefix, core, foundation, checker, base32, base64, relational11, prior, build = [Path("/fixture") / name for name in
            ("prefix", "core", "foundation", "checker", "base32", "base64", "relational11", "table21", "new")]
        core_result = {"stdlib": str(prefix / "lib/ocaml"), "package_dirs": {
            "zarith": str(prefix / "lib/zarith"), "camlp5": str(prefix / "lib/camlp5")}}
        recipe = checked.checked_parts56_recipe(prefix, core, foundation, checker, base32, base64, relational11, prior, build,
            core_result, catalog, rel_units, prior_units, prior_scopes, units, scopes)
        self.assertEqual(len(recipe), 62)
        self.assertEqual([row["label"] for row in recipe], ["compile_Checked_parts56_prestate"] +
            ["compile_" + unit for unit in units] +
            ["compile_Native_checked_parts56_export_audit", "compile_Checked_parts56_ledger", "link", "objinfo", "checked_parts56_replay"])
        available = set(catalog["load_order"][:118] + rel_units + prior_units) | {"Hol_loader", "Hol_fast"}
        for unit, row in zip(units, recipe[1:57]):
            command = row["command"]
            self.assertEqual([command[i+1] for i, arg in enumerate(command) if arg == "-open"], scopes[unit])
            self.assertIn("-pp", command)
            self.assertTrue(set(scopes[unit]) <= available)
            original = catalog["load_order"][22:catalog["load_order"].index(unit)]
            self.assertEqual(scopes[unit], ["Hol_loader", "Hol_fast", "Con_leche"] + [name for name in original if name in available])
            available.add(unit)
        old_recipe = checked.table.table21_recipe(prefix, core, foundation, checker, base32, base64, relational11,
            prior, core_result, catalog, rel_units, prior_units, prior_scopes)
        old_link = next(row["command"] for row in old_recipe if row["label"] == "link")
        new_link = next(row["command"] for row in recipe if row["label"] == "link")
        old_objects = old_link[old_link.index("zarith.cma") + 1:-2]
        new_objects = new_link[new_link.index("zarith.cma") + 1:-2]
        self.assertEqual(new_objects, old_objects + [str(build / "checked_parts56_prestate.cmo")] +
            [str(build / (unit.lower() + ".cmo")) for unit in units] +
            [str(build / "native_checked_parts56_export_audit.cmo"), str(build / "checked_parts56_ledger.cmo")])
        self.assertEqual(recipe[-1]["seconds"], 600)


if __name__ == "__main__":
    unittest.main()
