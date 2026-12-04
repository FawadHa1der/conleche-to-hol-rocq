#!/usr/bin/env python3
"""Synthetic checked_parts4 phase/state/statement acceptance tests; no HOL execution."""
import hashlib
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from rebuild_hol_checked_parts4_v2 import AUDIT_MARKER, AUDITOR_SHA, PRESTATE_SHA, audit_log
import rebuild_hol_checked_parts4_v2 as checked
from test_hol_checked_parts56 import EXPECTED as CHECKED_EXPECTED, PREVIOUS as PRIOR_TABLE, fixture as checked_fixture

PREVIOUS = checked.checked.audit_log(checked_fixture(), CHECKED_EXPECTED, PRIOR_TABLE)

EXPECTED = [{"name": f"fixture.F{i}", "conclusion_hex": "43"} for i in range(9)]


def fixture():
    lines = [checked_fixture()]
    lines += [f"[NATIVE CHECKED PARTS4 EXPORT] {r['name']} 43" for r in EXPECTED]
    lines += [AUDIT_MARKER]
    lines += [f"CLOUD_CHECKED_PARTS4_CLOSED\t{r['name']}\t0\t0" for r in EXPECTED]
    for kind, count in (("AXIOM", 3), ("DEFINITION", 146), ("REWRITE", 34)):
        lines += [f"CLOUD_CHECKED_PARTS4_TERM\t{kind}\t{i}\t0\t0\t43" for i in range(count)]
    return "\n".join(lines + ["CLOUD_CHECKED_PARTS4_TYPE\t0\t62\t0", "CLOUD_CHECKED_PARTS4_CONSTANT\t0\t54\t43",
                               "CLOUD_CHECKED_PARTS4_PASS exports=9 axioms=3 definitions=146 rewrites=34 new_definitions=6"])


class CheckedParts4Tests(unittest.TestCase):
    def check(self, text):
        return audit_log(text, EXPECTED, PREVIOUS)

    def test_complete_fixture_measures_delta(self):
        self.assertEqual(self.check(fixture())["new_definitions_observed"], 6)

    def test_missing_duplicate_and_reordered_markers(self):
        end = fixture().splitlines()[-1]
        for text in (fixture().replace(AUDIT_MARKER, ""), fixture().replace(AUDIT_MARKER, AUDIT_MARKER + "\n" + AUDIT_MARKER),
                     fixture().replace(end, ""), fixture() + "\n" + end,
                     fixture().replace(AUDIT_MARKER, "").replace("[NATIVE CHECKED PARTS4 EXPORT] fixture.F0 43", AUDIT_MARKER + "\n[NATIVE CHECKED PARTS4 EXPORT] fixture.F0 43")):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_embedded_checked_parts56_required_and_phase_order(self):
        for text in (fixture().replace("CLOUD_CHECKED_PARTS56_PASS", "MISSING_CHECKED_PARTS56_PASS"),
                     "[NATIVE CHECKED PARTS4 EXPORT] unexpected 43\n" + fixture()):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_exact_exports_and_closedness(self):
        row = "[NATIVE CHECKED PARTS4 EXPORT] fixture.F0 43"
        for text in (fixture().replace(row, row.replace(" 43", " 44")), fixture().replace(row, row.replace("F0", "F1")),
                     fixture().replace("CLOUD_CHECKED_PARTS4_CLOSED\tfixture.F0\t0\t0", "CLOUD_CHECKED_PARTS4_CLOSED\tfixture.F0\t0\t1"),
                     fixture().replace("CLOUD_CHECKED_PARTS4_CLOSED\tfixture.F0\t0\t0", "CLOUD_CHECKED_PARTS4_CLOSED\tfixture.F0\t1\t0")):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_preserves_axioms_rewrites_and_definition_tail(self):
        for kind, index in (("AXIOM", 0), ("REWRITE", 0), ("DEFINITION", 6)):
            row = f"CLOUD_CHECKED_PARTS4_TERM\t{kind}\t{index}\t0\t0\t43"
            with self.assertRaises(ValueError):
                self.check(fixture().replace(row, row[:-2] + "44"))

    def test_state_hypotheses_missing_rows_delta_and_registries(self):
        for text in (fixture().replace("CLOUD_CHECKED_PARTS4_TERM\tAXIOM\t0\t0", "CLOUD_CHECKED_PARTS4_TERM\tAXIOM\t0\t1"),
                     fixture().replace("CLOUD_CHECKED_PARTS4_TERM\tDEFINITION\t145\t0\t0\t43", ""),
                     fixture().replace("new_definitions=6", "new_definitions=7"),
                     fixture().replace("CLOUD_CHECKED_PARTS4_CONSTANT\t0\t54\t43", "CLOUD_CHECKED_PARTS4_CONSTANT\t0\t54\t44")):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_error_and_trailing_output_rejected(self):
        for text in (fixture() + "\ntrailing", fixture().replace(AUDIT_MARKER, "Exception: failure\n" + AUDIT_MARKER)):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_auditor_source_pins(self):
        for name, expected in (("checked_parts4_prestate.ml", PRESTATE_SHA), ("checked_parts4_ledger.ml", AUDITOR_SHA)):
            self.assertEqual(hashlib.sha256((Path(__file__).parent / name).read_bytes()).hexdigest(), expected)

    def test_invalid_registry_and_term_encodings(self):
        for text in (fixture().replace("CLOUD_CHECKED_PARTS4_TYPE\t0\t62\t0", "CLOUD_CHECKED_PARTS4_TYPE\t0\t6\t0"),
                     fixture().replace("CLOUD_CHECKED_PARTS4_TYPE\t0\t62\t0", "CLOUD_CHECKED_PARTS4_TYPE\t0\t62\t-1"),
                     fixture().replace("CLOUD_CHECKED_PARTS4_TERM\tDEFINITION\t0\t0\t0\t43", "CLOUD_CHECKED_PARTS4_TERM\tDEFINITION\t0\t0\t-1\t43"),
                     fixture().replace("CLOUD_CHECKED_PARTS4_TERM\tDEFINITION\t0\t0\t0\t43", "CLOUD_CHECKED_PARTS4_TERM\tDEFINITION\t0\t0\t0\txx")):
            with self.assertRaises(ValueError):
                self.check(text)

    def test_unobserved_predecessor_and_budget_refuse_without_io_or_runner(self):
        with patch.object(checked, "CHECKED_PARTS56_RESULT_SHA", None), \
             patch.object(checked.linux_job, "sha", side_effect=AssertionError("no file access")) as hashes, \
             patch.object(checked.linux_job, "run", side_effect=AssertionError("no proof launch")) as runner:
            with self.assertRaisesRegex(ValueError, "anchors are not yet reviewed"):
                checked.verify_predecessor(*([Path("/missing")] * 9))
            hashes.assert_not_called()
            runner.assert_not_called()
        with patch.object(checked, "CHECKED_PARTS56_RESULT_SHA", "1" * 64), \
             patch.object(checked, "CHECKED_PARTS56_LEDGER_SHA", "2" * 64), \
             patch.object(checked, "RUNTIME_SECONDS", None):
            with self.assertRaisesRegex(ValueError, "runtime budget"):
                checked.require_actual_predecessor_contract()

    def test_candidate_main_refuses_before_paths_or_mutation(self):
        flags = ("prefix", "core-build", "foundation-build", "checker5-build", "base32-build", "base64-build",
                 "relational11-build", "table21-build", "checked-parts56-build", "build-dir", "evidence")
        argv = ["candidate"]
        for flag in flags:
            argv += ["--" + flag, "/fixture/missing"]
        argv += ["--execute"]
        with patch.object(checked, "CHECKED_PARTS56_RESULT_SHA", None), \
             patch.object(sys, "argv", argv), \
             patch.object(Path, "resolve", side_effect=AssertionError("no path resolution")) as resolve, \
             patch.object(Path, "mkdir", side_effect=AssertionError("no directory mutation")) as mkdir, \
             patch.object(checked.linux_job, "run", side_effect=AssertionError("no proof execution")) as run:
            with self.assertRaisesRegex(ValueError, "anchors are not yet reviewed"):
                checked.main()
            resolve.assert_not_called()
            mkdir.assert_not_called()
            run.assert_not_called()

    def test_bound_identity_still_requires_full_predecessor_review(self):
        args = tuple(Path("/fixture") / str(i) for i in range(9))
        pins = [checked.CHECKED_PARTS56_RESULT_SHA, checked.CHECKED_PARTS56_LEDGER_SHA,
                checked.PREDECESSOR_REVIEW_SHA, checked.PREDECESSOR_ACTUAL_REVIEW_SHA]
        with patch.object(checked.linux_job, "sha", side_effect=pins), \
             patch.object(checked.checked_review, "verify_checked_parts56_result", side_effect=ValueError("forged receipt")) as full_review:
            with self.assertRaisesRegex(ValueError, "forged receipt"):
                checked.verify_predecessor(*args)
            full_review.assert_called_once_with(*args)

    def test_wrong_identity_or_timing_link_refused(self):
        args = tuple(Path("/fixture") / str(i) for i in range(9))
        with patch.object(checked.linux_job, "sha", return_value="0" * 64), \
             patch.object(checked.checked_review, "verify_checked_parts56_result") as full_review:
            with self.assertRaisesRegex(ValueError, "predecessor identity"):
                checked.verify_predecessor(*args)
            full_review.assert_not_called()
        pins = [checked.CHECKED_PARTS56_RESULT_SHA, checked.CHECKED_PARTS56_LEDGER_SHA,
                checked.PREDECESSOR_REVIEW_SHA, checked.PREDECESSOR_ACTUAL_REVIEW_SHA]
        result = {"commands": [{"receipt_sha256": "0" * 64}]}
        with patch.object(checked.linux_job, "sha", side_effect=pins), \
             patch.object(checked.checked_review, "verify_checked_parts56_result", return_value=(result, {}, [])):
            with self.assertRaisesRegex(ValueError, "timing receipt"):
                checked.verify_predecessor(*args)

    def test_same_process_predecessor_must_match_complete_ledger(self):
        changed = dict(PREVIOUS)
        changed["new_definitions_observed"] += 1
        with self.assertRaisesRegex(ValueError, "same-process checked_parts56"):
            audit_log(fixture(), EXPECTED, changed)

    def test_exact_sources_scopes_and_old_link_prefix(self):
        cloud = Path(__file__).resolve().parent
        contract, units, sources, expected, provenance, scopes = checked.source_contract(cloud)
        self.assertEqual((len(units), len(sources), len(expected)), (4, 7, 9))
        prefix, core, foundation, checker, base32, base64, relational11, table21, prior, build = [
            Path("/fixture") / name for name in ("prefix", "core", "foundation", "checker", "base32", "base64", "relational11", "table21", "checked56", "new")]
        core_result = {"stdlib": str(prefix / "lib/ocaml"), "package_dirs": {
            "zarith": str(prefix / "lib/zarith"), "camlp5": str(prefix / "lib/camlp5")}}
        recipe = checked.checked_parts4_recipe(prefix, core, foundation, checker, base32, base64,
            relational11, table21, prior, build, core_result, contract, units, scopes)
        self.assertEqual(len(recipe), 10)
        self.assertEqual([row["label"] for row in recipe], ["compile_Checked_parts4_prestate"] +
            ["compile_" + unit for unit in units] + ["compile_Native_checked_parts4_export_audit", "compile_Checked_parts4_ledger", "link", "objinfo", "checked_parts4_replay"])
        for unit, row in zip(units, recipe[1:5]):
            command = row["command"]
            self.assertEqual([command[i + 1] for i, value in enumerate(command) if value == "-open"], scopes[unit])
            self.assertIn("-pp", command)
        self.assertEqual(scopes[units[-1]], ["Hol_loader", "Hol_fast"])
        catalog, rel_units, table_units, table_scopes, old_units, _, _, _, old_scopes = contract
        old_recipe = checked.checked.checked_parts56_recipe(prefix, core, foundation, checker, base32,
            base64, relational11, table21, prior, core_result, catalog, rel_units, table_units, table_scopes, old_units, old_scopes)
        old_link = next(row["command"] for row in old_recipe if row["label"] == "link")
        new_link = next(row["command"] for row in recipe if row["label"] == "link")
        old_objects = old_link[old_link.index("zarith.cma") + 1:-2]
        new_objects = new_link[new_link.index("zarith.cma") + 1:-2]
        self.assertEqual(new_objects, old_objects + [str(build / "checked_parts4_prestate.cmo")] +
            [str(build / (unit.lower() + ".cmo")) for unit in units] +
            [str(build / "native_checked_parts4_export_audit.cmo"), str(build / "checked_parts4_ledger.cmo")])
        self.assertEqual(recipe[-1]["seconds"], 720)


if __name__ == "__main__":
    unittest.main()

