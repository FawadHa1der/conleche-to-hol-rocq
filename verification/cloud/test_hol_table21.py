#!/usr/bin/env python3
"""Synthetic table21 phase/state/statement acceptance tests; no HOL execution."""
import hashlib
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from rebuild_hol_table21 import AUDIT_MARKER, AUDITOR_SHA, PRESTATE_SHA, audit_log
import rebuild_hol_table21 as table
from test_hol_relational11 import EXPECTED as RELATIONAL_EXPECTED, BASE64_EXPECTED, BASE32_EXPECTED, CHECKER_EXPECTED, FOUNDATION_EXPECTED, fixture as relational_fixture

PREVIOUS = table.relational.audit_log(relational_fixture(), RELATIONAL_EXPECTED, BASE64_EXPECTED,
    BASE32_EXPECTED, CHECKER_EXPECTED, FOUNDATION_EXPECTED)

EXPECTED = [{"name": f"fixture.E{i}", "conclusion_hex": "43"} for i in range(122)]


def fixture():
    lines = [relational_fixture()]
    lines += [f"[NATIVE TABLE21 EXPORT] {r['name']} 43" for r in EXPECTED]
    lines += [AUDIT_MARKER]
    lines += [f"CLOUD_TABLE21_CLOSED\t{r['name']}\t0\t0" for r in EXPECTED]
    for kind, count in (("AXIOM", 3), ("DEFINITION", 134), ("REWRITE", 34)):
        lines += [f"CLOUD_TABLE21_TERM\t{kind}\t{i}\t0\t0\t43" for i in range(count)]
    return "\n".join(lines + ["CLOUD_TABLE21_TYPE\t0\t62\t0", "CLOUD_TABLE21_CONSTANT\t0\t54\t43",
                               "CLOUD_TABLE21_PASS exports=122 axioms=3 definitions=134 rewrites=34 new_definitions=5"])


class Table21Tests(unittest.TestCase):
    def check(self, text):
        return audit_log(text, EXPECTED, PREVIOUS)

    def test_complete_fixture_measures_delta(self):
        self.assertEqual(self.check(fixture())["new_definitions_observed"], 5)

    def test_missing_duplicate_and_reordered_markers(self):
        end = fixture().splitlines()[-1]
        for text in (fixture().replace(AUDIT_MARKER, ""), fixture().replace(AUDIT_MARKER, AUDIT_MARKER + "\n" + AUDIT_MARKER),
                     fixture().replace(end, ""), fixture() + "\n" + end,
                     fixture().replace(AUDIT_MARKER, "").replace("[NATIVE TABLE21 EXPORT] fixture.E0 43", AUDIT_MARKER + "\n[NATIVE TABLE21 EXPORT] fixture.E0 43")):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_embedded_relational11_required_and_phase_order(self):
        for text in (fixture().replace("CLOUD_RELATIONAL11_PASS", "MISSING_RELATIONAL11_PASS"),
                     "[NATIVE TABLE21 EXPORT] unexpected 43\n" + fixture()):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_exact_exports_and_closedness(self):
        row = "[NATIVE TABLE21 EXPORT] fixture.E0 43"
        for text in (fixture().replace(row, row.replace(" 43", " 44")), fixture().replace(row, row.replace("E0", "E1")),
                     fixture().replace("CLOUD_TABLE21_CLOSED\tfixture.E0\t0\t0", "CLOUD_TABLE21_CLOSED\tfixture.E0\t0\t1"),
                     fixture().replace("CLOUD_TABLE21_CLOSED\tfixture.E0\t0\t0", "CLOUD_TABLE21_CLOSED\tfixture.E0\t1\t0")):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_preserves_axioms_rewrites_and_definition_tail(self):
        for kind, index in (("AXIOM", 0), ("REWRITE", 0), ("DEFINITION", 5)):
            row = f"CLOUD_TABLE21_TERM\t{kind}\t{index}\t0\t0\t43"
            with self.assertRaises(ValueError):
                self.check(fixture().replace(row, row[:-2] + "44"))

    def test_state_hypotheses_missing_rows_delta_and_registries(self):
        for text in (fixture().replace("CLOUD_TABLE21_TERM\tAXIOM\t0\t0", "CLOUD_TABLE21_TERM\tAXIOM\t0\t1"),
                     fixture().replace("CLOUD_TABLE21_TERM\tDEFINITION\t133\t0\t0\t43", ""),
                     fixture().replace("new_definitions=5", "new_definitions=6"),
                     fixture().replace("CLOUD_TABLE21_CONSTANT\t0\t54\t43", "CLOUD_TABLE21_CONSTANT\t0\t54\t44")):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_error_and_trailing_output_rejected(self):
        for text in (fixture() + "\ntrailing", fixture().replace(AUDIT_MARKER, "Exception: failure\n" + AUDIT_MARKER)):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_auditor_source_pins(self):
        for name, expected in (("table21_prestate.ml", PRESTATE_SHA), ("table21_ledger.ml", AUDITOR_SHA)):
            self.assertEqual(hashlib.sha256((Path(__file__).parent / name).read_bytes()).hexdigest(), expected)

    def test_invalid_registry_and_term_encodings(self):
        for text in (fixture().replace("CLOUD_TABLE21_TYPE\t0\t62\t0", "CLOUD_TABLE21_TYPE\t0\t6\t0"),
                     fixture().replace("CLOUD_TABLE21_TYPE\t0\t62\t0", "CLOUD_TABLE21_TYPE\t0\t62\t-1"),
                     fixture().replace("CLOUD_TABLE21_TERM\tDEFINITION\t0\t0\t0\t43", "CLOUD_TABLE21_TERM\tDEFINITION\t0\t0\t-1\t43"),
                     fixture().replace("CLOUD_TABLE21_TERM\tDEFINITION\t0\t0\t0\t43", "CLOUD_TABLE21_TERM\tDEFINITION\t0\t0\t0\txx")):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_wrong_predecessor_identity_stops_before_receipt_acceptance(self):
        with tempfile.TemporaryDirectory() as temporary:
            prior = Path(temporary)
            (prior / "relational11-result.json").write_text('{"status":"forged_success"}')
            with patch.object(table.relational_review, "verify_relational11_result") as full_review:
                with self.assertRaisesRegex(ValueError, "predecessor identity"):
                    table.verify_predecessor(prior, prior, prior, prior, prior, prior, prior)
                full_review.assert_not_called()

    def test_pinned_identity_still_requires_complete_predecessor_review(self):
        args = tuple(Path("/fixture") / str(i) for i in range(7))
        with patch.object(table.linux_job, "sha", side_effect=[table.RELATIONAL11_RESULT_SHA, table.RELATIONAL11_LEDGER_SHA, table.PREDECESSOR_REVIEW_SHA]), \
             patch.object(table.relational_review, "verify_relational11_result", side_effect=ValueError("forged receipt")) as full_review:
            with self.assertRaisesRegex(ValueError, "forged receipt"):
                table.verify_predecessor(*args)
            full_review.assert_called_once_with(*args)

    def test_same_process_predecessor_must_match_complete_ledger(self):
        changed = dict(PREVIOUS)
        changed["new_definitions_observed"] += 1
        with self.assertRaisesRegex(ValueError, "same-process relational11"):
            audit_log(fixture(), EXPECTED, changed)

    def test_exact_source_contract_and_recipe_link_prefix(self):
        cloud = Path(__file__).resolve().parent
        catalog, prior_units, units, sources, expected, provenance, scopes = table.source_contract(cloud)
        self.assertEqual((len(units), len(sources), len(expected)), (21, 24, 122))
        prefix, core, foundation, checker, base32, base64, prior, build = [Path("/fixture") / n for n in
            ("prefix", "core", "foundation", "checker", "base32", "base64", "relational11", "new")]
        core_result = {"stdlib": str(prefix / "lib/ocaml"), "package_dirs": {
            "zarith": str(prefix / "lib/zarith"), "camlp5": str(prefix / "lib/camlp5")}}
        recipe = table.table21_recipe(prefix, core, foundation, checker, base32, base64, prior, build,
                                       core_result, catalog, prior_units, units, scopes)
        self.assertEqual(len(recipe), 27)
        self.assertEqual([row["label"] for row in recipe], ["compile_Table21_prestate"] +
                         ["compile_" + unit for unit in units] +
                         ["compile_Native_table21_export_audit", "compile_Table21_ledger", "link", "objinfo", "table21_replay"])
        for unit, row in zip(units, recipe[1:22]):
            command = row["command"]
            self.assertEqual([command[i + 1] for i, arg in enumerate(command) if arg == "-open"], scopes[unit])
            self.assertIn("-pp", command)
        prior_recipe = table.relational.relational11_recipe(prefix, core, foundation, checker, base32, base64,
                                                             prior, core_result, catalog, prior_units)
        old_link = next(row["command"] for row in prior_recipe if row["label"] == "link")
        new_link = next(row["command"] for row in recipe if row["label"] == "link")
        old_objects = old_link[old_link.index("zarith.cma") + 1:-2]
        new_objects = new_link[new_link.index("zarith.cma") + 1:-2]
        self.assertEqual(new_objects, old_objects + [str(build / "table21_prestate.cmo")] +
                         [str(build / (unit.lower() + ".cmo")) for unit in units] +
                         [str(build / "native_table21_export_audit.cmo"), str(build / "table21_ledger.cmo")])
        self.assertEqual(recipe[-1]["seconds"], 480)
        self.assertEqual(scopes["Source_table_graded_transfer"], ["Hol_loader", "Hol_fast"])
        self.assertEqual(scopes["Source_table_type_laws"], ["Hol_loader", "Hol_fast"])
        self.assertEqual(scopes["Source_table_field_laws"], ["Hol_loader", "Hol_fast", "Con_leche",
            "Source_projection_fields", "Source_projection_types", "Source_table_flatten", "Source_table_records"])


if __name__ == "__main__":
    unittest.main()
