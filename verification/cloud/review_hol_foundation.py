#!/usr/bin/env python3
"""Verify actual foundation receipts and state without launching proof tools."""
import argparse
import hashlib
import json
from pathlib import Path
import shlex
import sys

import hol_evidence
import linux_job
import rebuild_hol_foundation as foundation


def foundation_recipe(prefix, core, build, core_result, units):
    stdlib = Path(core_result["stdlib"])
    dirs = {k: Path(v) for k, v in core_result["package_dirs"].items()}
    ocamlc = prefix / "bin/ocamlc"
    include = ["-I", str(stdlib), "-I", str(stdlib / "unix"), "-I", str(dirs["zarith"]), "-I", str(core), "-I", str(build)]
    pp = shlex.join([str(prefix / "bin/camlp5r"), "-I", str(dirs["camlp5"]), "pa_lexer.cmo", "pa_extend.cmo", "q_MLast.cmo", "-I", str(core), "pa_j.cmo"])
    rows = []
    def add(label, command, outputs):
        rows.append({"label": label, "command": [str(x) for x in command], "outputs": [str(x) for x in outputs]})
    def compile(unit, opens, preprocess=True):
        name = unit.lower()
        command = [ocamlc, "-w", "-a", *include]
        for opened in opens:
            command += ["-open", opened]
        if preprocess:
            command += ["-pp", pp]
        add("compile_" + unit, command + ["-c", name + ".ml", "-o", name + ".cmo"],
            [build / (name + ".cmo"), build / (name + ".cmi")])
    compile("Foundation_prestate", [], False)
    opens = ["Hol_loader", "Hol_fast"]
    for unit in units:
        compile(unit, opens)
        opens.append(unit)
    compile("Native_foundation_export_audit", [], False)
    compile("Foundation_ledger", [], False)
    objects = [core / (n + ".cmo") for n in ("bignum", "hol_loader", "hol_fast", "native_core_audit")]
    objects += [build / "foundation_prestate.cmo"]
    objects += [build / (u.lower() + ".cmo") for u in units]
    objects += [build / "native_foundation_export_audit.cmo", build / "foundation_ledger.cmo"]
    add("link", [ocamlc, *include, "unix.cma", "zarith.cma", *objects, "-o", "foundation.byte"], [build / "foundation.byte"])
    add("objinfo", [prefix / "bin/ocamlobjinfo", build / "foundation.byte"], [])
    add("foundation_replay", [prefix / "bin/ocamlrun", build / "foundation.byte"], [])
    return rows


def verify_foundation_result(core, prefix, build):
    """Reconstruct trusted inputs/recipe; never trust labels or status alone."""
    core = core.resolve(strict=True)
    prefix = prefix.resolve(strict=True)
    build = build.resolve(strict=True)
    core_result = foundation.verify_core_result(core, prefix)
    result = json.loads((build / "foundation-result.json").read_text())
    if (result["status"] != "fresh_foundation17_exact416_export_audit_passed" or result["full_port_complete"] or
            result["port_proof_acceptance"] or result["historical_registry_identity_claimed"]):
        raise ValueError("invalid foundation acceptance boundary")
    repo = Path(__file__).resolve().parents[2]
    logs = repo / "verification/logs"
    ledger_path = logs / "hol-native-foundation17-export-ledger-v1.json"
    proposal_path = logs / "hol-native-foundation17-start-proposal-v1.json"
    catalog_path = logs / "hol-native-base774-feasibility-v1.json"
    for path, expected in ((ledger_path, foundation.LEDGER_SHA), (proposal_path, foundation.PROPOSAL_SHA), (catalog_path, foundation.CATALOG_SHA)):
        if linux_job.sha(path) != expected:
            raise ValueError("changed immutable foundation metadata")
    if result["expected_export_ledger_sha256"] != foundation.LEDGER_SHA:
        raise ValueError("unexpected foundation export contract")
    proposal = json.loads(proposal_path.read_text())
    catalog = {r["unit"]: r for r in json.loads(catalog_path.read_text())["rows"]}
    units = [Path(name).stem.capitalize() for name in proposal["initial_objects"][:-1]]
    if len(units) != 17 or len(set(units)) != 17:
        raise ValueError("wrong foundation source set")
    sources = {}
    for unit in units:
        source = repo / "hol-light" / (unit.lower() + ".ml")
        if linux_job.sha(source) != catalog[unit]["artifacts"]["ml"]["sha256"]:
            raise ValueError("wrong foundation source: " + unit)
        sources[source.name] = source
    auditor = logs / "hol-native-foundation-export-audit-v1.ml"
    expected_auditor = next(h for p, h in proposal["pinned_files"].items() if p.endswith("hol-native-foundation-export-audit-v1.ml"))
    if linux_job.sha(auditor) != expected_auditor:
        raise ValueError("wrong historical foundation auditor")
    sources["native_foundation_export_audit.ml"] = auditor
    for name in ("foundation_prestate.ml", "foundation_ledger.ml"):
        sources[name] = Path(__file__).parent / name
    for name, source in sources.items():
        if linux_job.sha(build / name) != linux_job.sha(source):
            raise ValueError("staged foundation source mismatch: " + name)
    base = dict(core_result["inputs"])
    for path in [Path(foundation.__file__), Path(linux_job.__file__), Path(hol_evidence.__file__),
                 ledger_path, proposal_path, catalog_path, core / "bootstrap-result.json", *sources.values(),
                 *[build / n for n in sources]]:
        base[str(path.resolve())] = linux_job.sha(path)
    initial = json.loads((build / "inputs.json").read_text())
    if initial["inputs"] != base or initial["commands"] != []:
        raise ValueError("foundation initial inventory differs from complete reconstructed inputs")
    recipe = foundation_recipe(prefix, core, build, core_result, units)
    if len(recipe) != len(result["commands"]):
        raise ValueError("incomplete foundation command chain")
    checked = {}
    receipts = []
    growing = dict(base)
    for entry, expected in zip(result["commands"], recipe):
        if (entry["label"] != expected["label"] or entry["command"] != expected["command"] or
                entry["cwd"] != str(build) or set(entry["outputs"]) != set(expected["outputs"])):
            raise ValueError("foundation command does not implement reviewed recipe")
        receipt = hol_evidence.verify_command(entry, linux_job.sha(linux_job.__file__), checked)
        if receipt["inputs"] != growing:
            raise ValueError("foundation command missing source/library/prior-object provenance")
        growing.update(receipt["outputs"])
        receipts.append(receipt)
    if result["inputs"] != growing:
        raise ValueError("foundation final input/output inventory mismatch")
    hol_evidence.verify_input_chain(receipts, result["inputs"])
    if result["replay_attempt"] != result["commands"][-1]["attempt"] or result["objinfo_attempt"] != result["commands"][-2]["attempt"]:
        raise ValueError("foundation replay/metadata receipt linkage mismatch")
    log = Path(result["replay_attempt"]) / "command.log"
    ledger = foundation.audit_log(log.read_text(), json.loads(ledger_path.read_text()))
    if linux_job.sha(build / "foundation-ledger.json") != result["ledger_sha256"] or json.loads((build / "foundation-ledger.json").read_text()) != ledger:
        raise ValueError("foundation ledger differs from audited runtime log")
    return result, ledger, receipts


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for name in ("core-build", "prefix", "foundation-build", "report"):
        ap.add_argument("--" + name, type=Path, required=True)
    args = ap.parse_args()
    if args.report.exists():
        raise FileExistsError("fresh review path required")
    result, ledger, receipts = verify_foundation_result(args.core_build, args.prefix, args.foundation_build)
    report = {"status": "actual_foundation17_exact416_exports_and_full_receipt_chain_verified",
              "foundation_result": str(args.foundation_build / "foundation-result.json"),
              "foundation_result_sha256": linux_job.sha(args.foundation_build / "foundation-result.json"),
              "foundation_ledger_sha256": result["ledger_sha256"],
              "review_script_sha256": linux_job.sha(__file__),
              "command_count": len(receipts), "export_count": len(ledger["exports"]),
              "state_term_counts": {kind: len(rows) for kind, rows in ledger["terms"].items()},
              "new_definitions_observed": ledger["new_definitions_observed"],
              "registry_counts": {kind: len(rows) for kind, rows in ledger["state"].items()},
              "complete_reconstructed_source_toolchain_input_chain_verified": True,
              "exact_ordered_exports_and_zero_hypotheses_free_variables_verified": True,
              "fixed_core_axiom_audit_and_foundation_preserved_state_checks_executed": True,
              "all_command_receipt_hashes": [e["receipt_sha256"] for e in result["commands"]],
              "maximum_sampled_group_rss_bytes": max(r["sampled_peak_group_rss_bytes"] for r in receipts),
              "minimum_effective_headroom_bytes": min(r["minimum_headroom_bytes"] for r in receipts),
              "full_port_complete": False, "port_proof_acceptance": False,
              "scope": "Actual fresh17-unit foundation only. No historical446 runtime registry, stage2, or full-port completion. Review launches no compiler or HOL process."}
    with args.report.open("x") as stream:
        json.dump(report, stream, indent=2)
        stream.write("\n")
    print(json.dumps({k: report[k] for k in ("status", "command_count", "export_count", "state_term_counts", "new_definitions_observed")}))


if __name__ == "__main__":
    main()
