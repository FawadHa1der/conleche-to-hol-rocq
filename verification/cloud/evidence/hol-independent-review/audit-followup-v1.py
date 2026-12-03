#!/usr/bin/env python3
"""Independent read-only metadata checks; never invoke a proof tool."""
import ast
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def read(path):
    return json.loads(path.read_text())
def write_new(path, value):
    with path.open("x") as f:
        json.dump(value, f, indent=2)
        f.write("\n")

old = ROOT / "verification/cloud/evidence/hol-core-v2-failure/bootstrap-v2-exact-source.py"
new = ROOT / "verification/cloud/bootstrap_hol.py"
assert sha(old) == "4be53983a50eb858aff4b0bc8ea860304fd610f36c9f4dc627e87c2cfa2d8938"
assert sha(new) == "ccc8842406272d72c4252ba8d6c8e3935c8c584321fd9ccfad49d1bf4cb4c9ee"
needle = '("hol_core_ledger.ml", "hol_core_ledger", False)'
assert old.read_text().count(needle) == 1
assert old.read_text().replace(needle, needle.replace("False", "True")) == new.read_text()
failure = read(ROOT / "verification/cloud/evidence/hol-core-v2-failure/review.json")
assert sha(Path(failure["bootstrap_result"])) == failure["bootstrap_result_sha256"]
assert len(failure["commands"]) == 6
for n, row in enumerate(failure["commands"]):
    attempt = Path(row["attempt"])
    assert sha(attempt / "receipt.json") == row["receipt_sha256"]
    receipt = read(attempt / "receipt.json")
    assert receipt["exit_code"] == row["exit_code"] == (0 if n < 5 else 2)
    for name, digest in row["evidence_files"].items():
        assert sha(attempt / name) == digest
assert (ROOT / "verification/cloud/evidence/hol-core-v2-failure/compiler-error.log").read_bytes() == (Path(failure["commands"][-1]["attempt"]) / "command.log").read_bytes()
write_new(HERE / "core-recipe-followup-review-v1.json", {
    "status": "narrow_recipe_change_and_failed_attempt_independently_checked",
    "old_driver_sha256": sha(old), "new_driver_sha256": sha(new),
    "foundation_driver_sha256": sha(ROOT / "verification/cloud/rebuild_hol_foundation.py"),
    "exactly_one_preprocessing_flag_changed": True,
    "v2_receipts_hashed": 6, "v2_compiler_exit_codes": [0, 0, 0, 0, 0, 2],
    "v2_link_or_runtime_executed": False,
    "v2_failure_log_sha256": sha(Path(failure["commands"][-1]["attempt"]) / "command.log"),
    "source_review": "Ledger uses uppercase HOL value REFL; existing pinned Camlp5/pa_j preprocessing is required. Source, auditor, limits and acceptance criteria are unchanged. Independent installed-header count rejects a duplicate malformed header. The 35 existing HOL synthetic tests passed separately.",
    "proof_tools_invoked_by_reviewer": False, "proof_acceptance": False,
    "full_port_complete": False
})

catalog = ROOT / "verification/cloud/hol-baseline-export-catalog-v1.json"
decoding = ROOT / "verification/cloud/hol-baseline-export-decoding-v1.json"
c = read(catalog)
d = read(decoding)
assert c == read(Path("/tmp/hol-baseline-catalog-independent-v1.json"))
independent = read(Path("/tmp/hol-baseline-decoding-independent-v1.json"))
assert {k: v for k, v in d.items() if k != "catalog"} == {k: v for k, v in independent.items() if k != "catalog"}
assert c["expected_export_count"] == 2371 and c["project_units_covered"] == 342 and c["cohort_count"] == 16
historical = {}
for path, digest in c["input_pins"].items():
    assert sha(ROOT / path) == digest
    if path.startswith("verification/logs/"):
        raw = subprocess.check_output(["git", "show", "385e64f150e4ddb0a415c9cd060a5988fcdbda72:" + path], cwd=ROOT)
        assert hashlib.sha256(raw).hexdigest() == digest
        historical[path] = digest
write_new(HERE / "baseline-exports-review-v1.json", {
    "status": "source_only_expectations_independently_regenerated_and_reviewed",
    "generator_sha256": sha(ROOT / "verification/cloud/hol_baseline_export_catalog.py"),
    "catalog_sha256": sha(catalog), "decoding_report_sha256": sha(decoding),
    "catalog_regeneration_exact": True, "decoding_regeneration_equal_except_output_path": True,
    "historical_input_pins_matched_starting_git_commit": historical,
    "expected_export_count": 2371, "source_unit_count": 342, "cohort_count": 16,
    "decoder_source_sha256": c["input_pins"]["verification/cloud/evidence/hol-independent-review/decode_foundation_expected.py"],
    "source_review": "Only the pinned Decoder class is AST-extracted; module-level writes cannot run. Normal-Python assertion guard is required. All expected terms have exact raw hashes, complete structural decoding, well-typed applications, boolean conclusions, empty recorded hypotheses and no free term variables. Cohorts exactly partition the 342 baseline project source units; their enumeration is not a runtime load order.",
    "scope": "Expected statement structure only. Does not establish theorem derivability, fresh object/source or runtime identity, HOL state audit, native correspondence, or new proof acceptance.",
    "proof_tools_invoked_by_reviewer": False, "proof_acceptance": False,
    "full_port_complete": False
})
print("Independent follow-up records written; no proof tools invoked.")
