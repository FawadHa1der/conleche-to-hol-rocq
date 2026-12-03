#!/usr/bin/env python3
"""Validate actual checker5 source, command, state and export evidence read-only."""
import argparse
import json
from pathlib import Path

import hol_evidence
import linux_job
import rebuild_hol_checker5 as checker
import review_hol_foundation as foundation_review


def verify_checker5_result(core, prefix, prior, build):
    core = core.resolve(strict=True)
    prefix = prefix.resolve(strict=True)
    prior = prior.resolve(strict=True)
    build = build.resolve(strict=True)
    previous, previous_ledger, _ = foundation_review.verify_foundation_result(core, prefix, prior)
    core_result = json.loads((core / "bootstrap-result.json").read_text())
    result = json.loads((build / "checker5-result.json").read_text())
    if (result["status"] != "fresh_checker5_exact40_exports_and_state_extension_passed" or
            result["full_port_complete"] or result["port_proof_acceptance"] or result["historical_registry_identity_claimed"] or
            result["core_build"] != str(core) or result["foundation_build"] != str(prior) or result["prefix"] != str(prefix)):
        raise ValueError("invalid checker5 acceptance boundary or parent linkage")
    cloud = Path(__file__).parent
    repo = cloud.parent.parent
    logs = repo / "verification/logs"
    catalog_path = logs / "hol-native-base774-feasibility-v1.json"
    if linux_job.sha(catalog_path) != checker.foundation.CATALOG_SHA:
        raise ValueError("immutable source catalog changed")
    catalog = json.loads(catalog_path.read_text())
    if catalog["load_order"][17:22] != checker.UNITS:
        raise ValueError("checker5 source order differs")
    rows = {r["unit"]: r for r in catalog["rows"]}
    ledger_path = logs / "hol-native-checker5-export-ledger-v1.json"
    auditor = logs / "hol-native-checker5-export-audit-v1.ml"
    for path, expected in ((ledger_path, checker.LEDGER_SHA), (auditor, checker.OLD_AUDITOR_SHA),
                           (cloud / "checker5_prestate.ml", checker.PRESTATE_SHA), (cloud / "checker5_ledger.ml", checker.AUDITOR_SHA)):
        if linux_job.sha(path) != expected:
            raise ValueError("checker5 exact audit source/contract changed")
    if result["expected_export_ledger_sha256"] != checker.LEDGER_SHA:
        raise ValueError("checker5 expected export ledger differs")
    sources = {}
    for unit in checker.UNITS:
        path = repo / "hol-light" / (unit.lower() + ".ml")
        if linux_job.sha(path) != rows[unit]["artifacts"]["ml"]["sha256"]:
            raise ValueError("wrong checker5 mathematical source")
        sources[path.name] = path
    for name in ("checker5_prestate.ml", "checker5_ledger.ml"):
        sources[name] = cloud / name
    for name, path in sources.items():
        if linux_job.sha(path) != linux_job.sha(build / name):
            raise ValueError("staged checker5 source differs")
    base = dict(previous["inputs"])
    for path in [Path(checker.__file__), Path(foundation_review.__file__), prior / "foundation-result.json", prior / "foundation-ledger.json",
                 ledger_path, auditor, *sources.values(), *[build / n for n in sources]]:
        base[str(path.resolve())] = linux_job.sha(path)
    initial = json.loads((build / "inputs.json").read_text())
    if initial["inputs"] != base or initial["commands"] != []:
        raise ValueError("checker5 initial inventory is incomplete or changed")
    recipe = checker.checker5_recipe(prefix, core, prior, build, core_result, catalog["load_order"][:17])
    if len(recipe) != len(result["commands"]):
        raise ValueError("incomplete checker5 command chain")
    growing = dict(base)
    checked = {}
    receipts = []
    for entry, expected in zip(result["commands"], recipe):
        if (entry["label"] != expected["label"] or entry["command"] != expected["command"] or
                entry["cwd"] != str(build) or set(entry["outputs"]) != set(expected["outputs"])):
            raise ValueError("checker5 command does not implement exact recipe")
        receipt = hol_evidence.verify_command(entry, linux_job.sha(linux_job.__file__), checked)
        if receipt["inputs"] != growing:
            raise ValueError("checker5 source/library/prior-object chain incomplete")
        growing.update(receipt["outputs"])
        receipts.append(receipt)
    if growing != result["inputs"]:
        raise ValueError("checker5 final provenance inventory differs")
    hol_evidence.verify_input_chain(receipts, result["inputs"])
    if result["replay_attempt"] != result["commands"][-1]["attempt"] or result["objinfo_attempt"] != result["commands"][-2]["attempt"]:
        raise ValueError("checker5 runtime/metadata receipt linkage differs")
    ledger = checker.audit_log((Path(result["replay_attempt"]) / "command.log").read_text(),
                               json.loads(ledger_path.read_text()), previous_ledger["exports"])
    if ledger["embedded_foundation"] != previous_ledger:
        raise ValueError("same-process foundation differs from accepted prior ledger")
    if linux_job.sha(build / "checker5-ledger.json") != result["ledger_sha256"] or json.loads((build / "checker5-ledger.json").read_text()) != ledger:
        raise ValueError("checker5 recorded ledger differs from actual kernel log")
    return result, ledger, receipts


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for name in ("core-build", "prefix", "foundation-build", "checker5-build", "report"):
        ap.add_argument("--" + name, type=Path, required=True)
    args = ap.parse_args()
    if args.report.exists():
        raise FileExistsError("use a fresh review path")
    result, ledger, receipts = verify_checker5_result(args.core_build, args.prefix, args.foundation_build, args.checker5_build)
    report = {"status": "actual_checker5_exact40_exports_and_full_receipt_chain_verified",
              "checker5_result": str(args.checker5_build / "checker5-result.json"),
              "checker5_result_sha256": linux_job.sha(args.checker5_build / "checker5-result.json"),
              "checker5_ledger_sha256": result["ledger_sha256"], "review_script_sha256": linux_job.sha(__file__),
              "command_count": len(receipts), "export_count": len(ledger["exports"]),
              "state_term_counts": {kind: len(rows) for kind, rows in ledger["terms"].items()},
              "new_definitions_observed": ledger["new_definitions_observed"],
              "registry_counts": {kind: len(rows) for kind, rows in ledger["state"].items()},
              "same_process_foundation_exactly_preserved": True,
              "source_object_executable_receipt_chain_verified": True,
              "all_receipt_hashes": [e["receipt_sha256"] for e in result["commands"]],
              "maximum_sampled_group_rss_bytes": max(r["sampled_peak_group_rss_bytes"] for r in receipts),
              "minimum_effective_headroom_bytes": min(r["minimum_headroom_bytes"] for r in receipts),
              "full_port_complete": False, "port_proof_acceptance": False,
              "scope": "Actual five-install/con_leche cohort after exact foundation17; fresh mathematical prefix22 only, not historical446 registry identity or stage2."}
    with args.report.open("x") as stream:
        json.dump(report, stream, indent=2)
        stream.write("\n")
    print(json.dumps({k: report[k] for k in ("status", "command_count", "export_count", "state_term_counts", "new_definitions_observed")}))


if __name__ == "__main__":
    main()
