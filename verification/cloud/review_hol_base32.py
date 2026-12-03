#!/usr/bin/env python3
"""Read-only verification of actual base32 source/receipt/export/state evidence."""
import argparse
import json
from pathlib import Path

import hol_evidence
import linux_job
import rebuild_hol_base32 as base32
import review_hol_checker5 as checker_review


def verify_base32_result(core, prefix, foundation, prior, build):
    core = core.resolve(strict=True)
    prefix = prefix.resolve(strict=True)
    foundation = foundation.resolve(strict=True)
    prior = prior.resolve(strict=True)
    build = build.resolve(strict=True)
    previous, previous_ledger, _ = checker_review.verify_checker5_result(core, prefix, foundation, prior)
    core_result = json.loads((core / "bootstrap-result.json").read_text())
    result = json.loads((build / "base32-result.json").read_text())
    if (result["status"] != "fresh_base32_exact440_exports_and_state_extension_passed" or
            result["full_port_complete"] or result["port_proof_acceptance"] or result["historical_registry_identity_claimed"] or
            result["core_build"] != str(core) or result["foundation_build"] != str(foundation) or
            result["checker5_build"] != str(prior) or result["prefix"] != str(prefix)):
        raise ValueError("invalid base32 acceptance boundary or predecessor linkage")
    cloud = Path(__file__).parent
    repo = cloud.parent.parent
    logs = repo / "verification/logs"
    catalog_path = logs / "hol-native-base774-feasibility-v1.json"
    if linux_job.sha(catalog_path) != base32.checker.foundation.CATALOG_SHA:
        raise ValueError("immutable source catalog changed")
    catalog = json.loads(catalog_path.read_text())
    units = catalog["load_order"][22:54]
    if len(units) != 32 or len(set(units)) != 32:
        raise ValueError("wrong original base32 source order")
    rows = {r["unit"]: r for r in catalog["rows"]}
    ledger_path = logs / "hol-native-base32-export-ledger-v1.json"
    auditor = logs / "hol-native-base32-export-audit-v1.ml"
    for path, expected in ((ledger_path, base32.LEDGER_SHA), (auditor, base32.OLD_AUDITOR_SHA),
                           (cloud / "base32_prestate.ml", base32.PRESTATE_SHA), (cloud / "base32_ledger.ml", base32.AUDITOR_SHA)):
        if linux_job.sha(path) != expected:
            raise ValueError("base32 exact source/audit contract changed")
    expected = json.loads(ledger_path.read_text())
    if result["expected_export_ledger_sha256"] != base32.LEDGER_SHA or {r["name"].split(".", 1)[0] for r in expected} != set(units):
        raise ValueError("base32 export/source scope differs")
    sources = {}
    for unit in units:
        source = repo / "hol-light" / (unit.lower() + ".ml")
        if linux_job.sha(source) != rows[unit]["artifacts"]["ml"]["sha256"]:
            raise ValueError("base32 exact mathematical source differs")
        sources[source.name] = source
    sources["native_base32_export_audit.ml"] = auditor
    for name in ("base32_prestate.ml", "base32_ledger.ml"):
        sources[name] = cloud / name
    for name, source in sources.items():
        if linux_job.sha(source) != linux_job.sha(build / name):
            raise ValueError("staged base32 source differs")
    base = dict(previous["inputs"])
    for path in [Path(base32.__file__), Path(checker_review.__file__), prior / "checker5-result.json", prior / "checker5-ledger.json",
                 ledger_path, auditor, *sources.values(), *[build / n for n in sources]]:
        base[str(path.resolve())] = linux_job.sha(path)
    initial = json.loads((build / "inputs.json").read_text())
    if initial["inputs"] != base or initial["commands"] != []:
        raise ValueError("base32 initial input inventory incomplete or changed")
    recipe = base32.base32_recipe(prefix, core, foundation, prior, build, core_result, catalog["load_order"][:17], units)
    if len(recipe) != len(result["commands"]):
        raise ValueError("incomplete base32 command chain")
    growing = dict(base)
    checked = {}
    receipts = []
    for entry, expected_command in zip(result["commands"], recipe):
        if (entry["label"] != expected_command["label"] or entry["command"] != expected_command["command"] or
                entry["cwd"] != str(build) or set(entry["outputs"]) != set(expected_command["outputs"])):
            raise ValueError("base32 command does not implement exact reviewed recipe")
        receipt = hol_evidence.verify_command(entry, linux_job.sha(linux_job.__file__), checked)
        if receipt["inputs"] != growing:
            raise ValueError("base32 source/library/prior-object provenance incomplete")
        growing.update(receipt["outputs"])
        receipts.append(receipt)
    if result["inputs"] != growing:
        raise ValueError("base32 final provenance inventory differs")
    hol_evidence.verify_input_chain(receipts, result["inputs"])
    if result["replay_attempt"] != result["commands"][-1]["attempt"] or result["objinfo_attempt"] != result["commands"][-2]["attempt"]:
        raise ValueError("base32 runtime/metadata receipt linkage differs")
    ledger = base32.audit_log((Path(result["replay_attempt"]) / "command.log").read_text(), expected,
                             previous_ledger["exports"], previous_ledger["embedded_foundation"]["exports"])
    if ledger["embedded_checker5"] != previous_ledger:
        raise ValueError("same-process checker5 differs from accepted predecessor")
    if linux_job.sha(build / "base32-ledger.json") != result["ledger_sha256"] or json.loads((build / "base32-ledger.json").read_text()) != ledger:
        raise ValueError("base32 recorded ledger differs from actual kernel log")
    return result, ledger, receipts


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for name in ("core-build", "prefix", "foundation-build", "checker5-build", "base32-build", "report"):
        ap.add_argument("--" + name, type=Path, required=True)
    args = ap.parse_args()
    if args.report.exists():
        raise FileExistsError("use a fresh review path")
    result, ledger, receipts = verify_base32_result(args.core_build, args.prefix, args.foundation_build, args.checker5_build, args.base32_build)
    report = {"status": "actual_base32_exact440_exports_and_full_receipt_chain_verified",
              "base32_result": str(args.base32_build / "base32-result.json"),
              "base32_result_sha256": linux_job.sha(args.base32_build / "base32-result.json"),
              "base32_ledger_sha256": result["ledger_sha256"], "review_script_sha256": linux_job.sha(__file__),
              "command_count": len(receipts), "export_count": len(ledger["exports"]),
              "state_term_counts": {kind: len(rows) for kind, rows in ledger["terms"].items()},
              "new_definitions_observed": ledger["new_definitions_observed"],
              "registry_counts": {kind: len(rows) for kind, rows in ledger["state"].items()},
              "same_process_checker5_and_foundation_exactly_preserved": True,
              "source_object_executable_receipt_chain_verified": True,
              "all_receipt_hashes": [e["receipt_sha256"] for e in result["commands"]],
              "maximum_sampled_group_rss_bytes": max(r["sampled_peak_group_rss_bytes"] for r in receipts),
              "minimum_effective_headroom_bytes": min(r["minimum_headroom_bytes"] for r in receipts),
              "full_port_complete": False, "port_proof_acceptance": False,
              "scope": "Actual base32 after exact foundation17+checker5; fresh mathematical prefix54 only, not historical446 registry identity or stage2."}
    with args.report.open("x") as stream:
        json.dump(report, stream, indent=2)
        stream.write("\n")
    print(json.dumps({k: report[k] for k in ("status", "command_count", "export_count", "state_term_counts", "new_definitions_observed")}))


if __name__ == "__main__":
    main()
