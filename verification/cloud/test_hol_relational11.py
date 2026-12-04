#!/usr/bin/env python3
"""Synthetic relational11 phase/state/statement acceptance tests; no HOL execution."""
import hashlib
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from rebuild_hol_relational11 import AUDIT_MARKER, AUDITOR_SHA, PRESTATE_SHA, audit_log
import rebuild_hol_relational11 as relational
from test_hol_base64 import EXPECTED as BASE64_EXPECTED, BASE32_EXPECTED, CHECKER_EXPECTED, FOUNDATION_EXPECTED, fixture as base64_fixture

EXPECTED = [{"name": f"fixture.D{i}", "conclusion_hex": "43"} for i in range(22)]


def fixture():
    lines = [base64_fixture()]
    lines += [f"[NATIVE RELATIONAL11 EXPORT] {r['name']} 43" for r in EXPECTED]
    lines += [AUDIT_MARKER]
    lines += [f"CLOUD_RELATIONAL11_CLOSED\t{r['name']}\t0\t0" for r in EXPECTED]
    for kind, count in (("AXIOM", 3), ("DEFINITION", 129), ("REWRITE", 34)):
        lines += [f"CLOUD_RELATIONAL11_TERM\t{kind}\t{i}\t0\t0\t43" for i in range(count)]
    return "\n".join(lines + ["CLOUD_RELATIONAL11_TYPE\t0\t62\t0", "CLOUD_RELATIONAL11_CONSTANT\t0\t54\t43",
                               "CLOUD_RELATIONAL11_PASS exports=22 axioms=3 definitions=129 rewrites=34 new_definitions=5"])


class Relational11Tests(unittest.TestCase):
    def check(self, text):
        return audit_log(text, EXPECTED, BASE64_EXPECTED, BASE32_EXPECTED, CHECKER_EXPECTED, FOUNDATION_EXPECTED)

    def test_complete_fixture_measures_delta(self):
        self.assertEqual(self.check(fixture())["new_definitions_observed"], 5)

    def test_missing_duplicate_and_reordered_markers(self):
        end = fixture().splitlines()[-1]
        for text in (fixture().replace(AUDIT_MARKER, ""), fixture().replace(AUDIT_MARKER, AUDIT_MARKER + "\n" + AUDIT_MARKER),
                     fixture().replace(end, ""), fixture() + "\n" + end,
                     fixture().replace(AUDIT_MARKER, "").replace("[NATIVE RELATIONAL11 EXPORT] fixture.D0 43", AUDIT_MARKER + "\n[NATIVE RELATIONAL11 EXPORT] fixture.D0 43")):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_embedded_base64_required_and_phase_order(self):
        for text in (fixture().replace("CLOUD_BASE64_PASS", "MISSING_BASE64_PASS"),
                     "[NATIVE RELATIONAL11 EXPORT] unexpected 43\n" + fixture()):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_exact_exports_and_closedness(self):
        row = "[NATIVE RELATIONAL11 EXPORT] fixture.D0 43"
        for text in (fixture().replace(row, row.replace(" 43", " 44")), fixture().replace(row, row.replace("D0", "D1")),
                     fixture().replace("CLOUD_RELATIONAL11_CLOSED\tfixture.D0\t0\t0", "CLOUD_RELATIONAL11_CLOSED\tfixture.D0\t0\t1"),
                     fixture().replace("CLOUD_RELATIONAL11_CLOSED\tfixture.D0\t0\t0", "CLOUD_RELATIONAL11_CLOSED\tfixture.D0\t1\t0")):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_preserves_axioms_rewrites_and_definition_tail(self):
        for kind, index in (("AXIOM", 0), ("REWRITE", 0), ("DEFINITION", 5)):
            row = f"CLOUD_RELATIONAL11_TERM\t{kind}\t{index}\t0\t0\t43"
            with self.assertRaises(ValueError):
                self.check(fixture().replace(row, row[:-2] + "44"))

    def test_state_hypotheses_missing_rows_delta_and_registries(self):
        for text in (fixture().replace("CLOUD_RELATIONAL11_TERM\tAXIOM\t0\t0", "CLOUD_RELATIONAL11_TERM\tAXIOM\t0\t1"),
                     fixture().replace("CLOUD_RELATIONAL11_TERM\tDEFINITION\t128\t0\t0\t43", ""),
                     fixture().replace("new_definitions=5", "new_definitions=6"),
                     fixture().replace("CLOUD_RELATIONAL11_CONSTANT\t0\t54\t43", "CLOUD_RELATIONAL11_CONSTANT\t0\t54\t44")):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_error_and_trailing_output_rejected(self):
        for text in (fixture() + "\ntrailing", fixture().replace(AUDIT_MARKER, "Exception: failure\n" + AUDIT_MARKER)):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_auditor_source_pins(self):
        for name, expected in (("relational11_prestate.ml", PRESTATE_SHA), ("relational11_ledger.ml", AUDITOR_SHA)):
            self.assertEqual(hashlib.sha256((Path(__file__).parent / name).read_bytes()).hexdigest(), expected)

    def test_invalid_registry_and_term_encodings(self):
        for text in (fixture().replace("CLOUD_RELATIONAL11_TYPE\t0\t62\t0", "CLOUD_RELATIONAL11_TYPE\t0\t6\t0"),
                     fixture().replace("CLOUD_RELATIONAL11_TYPE\t0\t62\t0", "CLOUD_RELATIONAL11_TYPE\t0\t62\t-1"),
                     fixture().replace("CLOUD_RELATIONAL11_TERM\tDEFINITION\t0\t0\t0\t43", "CLOUD_RELATIONAL11_TERM\tDEFINITION\t0\t0\t-1\t43"),
                     fixture().replace("CLOUD_RELATIONAL11_TERM\tDEFINITION\t0\t0\t0\t43", "CLOUD_RELATIONAL11_TERM\tDEFINITION\t0\t0\t0\txx")):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_wrong_predecessor_identity_stops_before_receipt_acceptance(self):
        with tempfile.TemporaryDirectory() as temporary:
            prior = Path(temporary)
            (prior / "base64-result.json").write_text('{"status":"forged_success"}')
            with patch.object(relational.base64_review, "verify_base64_result") as full_review:
                with self.assertRaisesRegex(ValueError, "predecessor identity"):
                    relational.verify_predecessor(prior, prior, prior, prior, prior, prior)
                full_review.assert_not_called()

    def test_pinned_identity_still_requires_complete_predecessor_review(self):
        args = tuple(Path("/fixture") / str(i) for i in range(6))
        with patch.object(relational.linux_job, "sha", side_effect=[relational.BASE64_RESULT_SHA, relational.BASE64_LEDGER_SHA]), \
             patch.object(relational.base64_review, "verify_base64_result", side_effect=ValueError("forged receipt")) as full_review:
            with self.assertRaisesRegex(ValueError, "forged receipt"):
                relational.verify_predecessor(*args)
            full_review.assert_called_once_with(*args)

    def test_exact_source_contract_and_recipe_link_prefix(self):
        cloud = Path(__file__).resolve().parent
        catalog, units, sources, expected, provenance = relational.source_contract(cloud)
        self.assertEqual((len(units), len(sources), len(expected)), (11, 14, 22))
        prefix, core, foundation, checker, base32, prior, build = [Path("/fixture") / n for n in
            ("prefix", "core", "foundation", "checker", "base32", "base64", "new")]
        core_result = {"stdlib": str(prefix / "lib/ocaml"), "package_dirs": {
            "zarith": str(prefix / "lib/zarith"), "camlp5": str(prefix / "lib/camlp5")}}
        recipe = relational.relational11_recipe(prefix, core, foundation, checker, base32, prior, build, core_result, catalog, units)
        self.assertEqual(len(recipe), 17)
        self.assertEqual([row["label"] for row in recipe], ["compile_Relational11_prestate"] +
                         ["compile_" + unit for unit in units] +
                         ["compile_Native_relational11_export_audit", "compile_Relational11_ledger", "link", "objinfo", "relational11_replay"])
        for row in recipe[1:12]:
            command = row["command"]
            self.assertEqual([command[i + 1] for i, arg in enumerate(command) if arg == "-open"], ["Hol_loader", "Hol_fast"])
            self.assertIn("-pp", command)
        prior_recipe = relational.base64.base64_recipe(prefix, core, foundation, checker, base32, prior,
            core_result, catalog["load_order"][:17], catalog["load_order"][22:54], catalog["load_order"][54:118])
        old_link = next(row["command"] for row in prior_recipe if row["label"] == "link")
        new_link = next(row["command"] for row in recipe if row["label"] == "link")
        old_objects = old_link[old_link.index("zarith.cma") + 1:-2]
        new_objects = new_link[new_link.index("zarith.cma") + 1:-2]
        self.assertEqual(new_objects, old_objects + [str(build / "relational11_prestate.cmo")] +
                         [str(build / (unit.lower() + ".cmo")) for unit in units] +
                         [str(build / "native_relational11_export_audit.cmo"), str(build / "relational11_ledger.cmo")])
        self.assertEqual(recipe[-1]["seconds"], 480)


if __name__ == "__main__":
    unittest.main()
