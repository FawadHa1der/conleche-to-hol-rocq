#!/usr/bin/env python3
"""Exact relational11 replay after an audited Linux base64 prefix.

Freshly compiles 11 selected nested relational units and audits 22 exact exports.
The actual base64 and all predecessor receipts must validate before any build.
The fresh namespace opens Hol_loader and Hol_fast; original mathematical compile
argv are not available in the selected historical checkpoints.
"""
import argparse
import json
import os
from pathlib import Path
import re
import shlex
import traceback

import hol_evidence
import linux_job
import rebuild_hol_base64 as base64
import review_hol_base64 as base64_review

LEDGER_SHA = "0b95031341c4dbf709ec84df26dd90761e3b6d37e7d8689c14ff4bcb83e68ced"
OLD_AUDITOR_SHA = "bda850e17f378ccd75554678c9520be9b806611ec02e8cb9a6963081ea2a8c23"
PRESTATE_SHA = "d80a901ea5628406a3d49a89ab6808284b35c878ab14c6cf7091cc3d67a93f4f"
AUDITOR_SHA = "f0265c2594b63a7206e06968f8f50fccbf25ebcf02851ab2c294ed20cd5f070f"
AUDIT_MARKER = "[NATIVE RELATIONAL11 EXPORT AUDIT PASS] closed_exports=22 exactly_three_source_axioms=true"
SELECTION_SHA = "08122e49830e07cceb2c4e9f1eb32266e9aa8b2be319c80110e6eb11c8385347"
BASE64_RESULT_SHA = "1bb177d21ed82d46fa5f0f617ad30c89aad30e316f2c1f87732bb0f8db1bb94b"
BASE64_LEDGER_SHA = "52194776427e2879c8e5c7b582617df4dbf465ae56aa9d4c9eae7a02d703d0f2"


def verify_predecessor(core, prefix, foundation, checker_build, base32_build, prior):
    for name, digest in (("base64-result.json", BASE64_RESULT_SHA), ("base64-ledger.json", BASE64_LEDGER_SHA)):
        if linux_job.sha(prior / name) != digest:
            raise ValueError("wrong actual base64 predecessor identity: " + name)
    return base64_review.verify_base64_result(core, prefix, foundation, checker_build, base32_build, prior)


def source_contract(cloud):
    repo = cloud.parent.parent
    logs = repo / "verification/logs"
    selection_path = logs / "hol-native-relational11-selection-v1.json"
    ledger_path = logs / "hol-native-relational11-export-ledger-v1.json"
    auditor = logs / "hol-native-relational11-export-audit-v1.ml"
    catalog_path = logs / "hol-native-base774-feasibility-v1.json"
    for path, expected in ((selection_path, SELECTION_SHA), (ledger_path, LEDGER_SHA),
                           (auditor, OLD_AUDITOR_SHA), (catalog_path, base64.base32.checker.foundation.CATALOG_SHA),
                           (cloud / "relational11_prestate.ml", PRESTATE_SHA),
                           (cloud / "relational11_ledger.ml", AUDITOR_SHA)):
        if linux_job.sha(path) != expected:
            raise ValueError("changed relational11 source/audit contract: " + str(path))
    selection = json.loads(selection_path.read_text())
    catalog = json.loads(catalog_path.read_text())
    units = selection["topological_order"]
    records = {row["unit"]: row for row in selection["records"]}
    if len(units) != 11 or len(set(units)) != 11 or set(records) != set(units):
        raise ValueError("wrong relational11 selected source order")
    if selection["native_baseline_units"] != 185 or selection["expected_new_baseline_units"] != 199:
        raise ValueError("wrong historical cohort position")
    expected = json.loads(ledger_path.read_text())
    if len(expected) != 22 or {r["name"].split(".", 1)[0] for r in expected} != set(units):
        raise ValueError("relational11 exact export/source scope differs")
    sources = {}
    provenance = [selection_path, ledger_path, auditor, catalog_path]
    available = set(catalog["load_order"][:118]) | {"Hol_loader", "Hol_fast"}
    for unit in units:
        row = records[unit]
        path = repo / "hol-light" / (unit.lower() + ".ml")
        if linux_job.sha(path) != row["source_sha256"]:
            raise ValueError("wrong exact relational11 mathematical source: " + unit)
        deps = row["descriptor"]["required_initializers"]
        external = {d for d in deps if not d.startswith("Stdlib") and d not in available}
        if external or not set(row["source_open_dependencies"]) <= available:
            raise ValueError("relational11 dependency outside accepted prefix/order: " + unit)
        old_receipt = logs / Path(row["original_receipt"]).name
        if linux_job.sha(old_receipt) != row["original_receipt_sha256"]:
            raise ValueError("changed original source receipt: " + unit)
        provenance.append(old_receipt)
        sources[path.name] = path
        available.add(unit)
    sources["native_relational11_export_audit.ml"] = auditor
    for name in ("relational11_prestate.ml", "relational11_ledger.ml"):
        sources[name] = cloud / name
    return catalog, units, sources, expected, provenance


def audit_log(text, expected, expected_base64, expected_base32, expected_checker, expected_foundation):
    lines = text.splitlines()
    ends = [i for i, line in enumerate(lines) if line.startswith("CLOUD_BASE64_PASS ")]
    if len(ends) != 1:
        raise ValueError("missing/repeated embedded base64 replay")
    split = ends[0] + 1
    if any(line.startswith(("CLOUD_RELATIONAL11", "[NATIVE RELATIONAL11")) for line in lines[:split]):
        raise ValueError("relational11 audit precedes prior replay completion")
    prior = base64.audit_log("\n".join(lines[:split]), expected_base64, expected_base32, expected_checker, expected_foundation)
    after = lines[split:]
    for bad in ("Fatal error:", "Error in included file", "Exception:"):
        if bad in text:
            raise ValueError("runtime failure marker")
    final = [line for line in after if line.startswith("CLOUD_RELATIONAL11_PASS ")]
    if len(final) != 1 or not after or after[-1] != final[0] or after.count(AUDIT_MARKER) != 1:
        raise ValueError("missing/repeated/nonfinal relational11 pass marker")
    match = re.fullmatch(r"CLOUD_RELATIONAL11_PASS exports=22 axioms=3 definitions=(\d+) rewrites=34 new_definitions=(\d+)", final[0])
    if not match or int(match[1]) - int(match[2]) != len(prior["terms"]["DEFINITION"]):
        raise ValueError("invalid measured relational11 definition delta")
    exports = [line.removeprefix("[NATIVE RELATIONAL11 EXPORT] ").split() for line in after if line.startswith("[NATIVE RELATIONAL11 EXPORT] ")]
    if len(expected) != 22 or len({r["name"] for r in expected}) != 22 or exports != [[r["name"], r["conclusion_hex"]] for r in expected]:
        raise ValueError("relational11 exact export names/order/statements differ")
    audit_index = after.index(AUDIT_MARKER)
    if any(line.startswith("[NATIVE RELATIONAL11 EXPORT] ") for line in after[audit_index:]) or any(line.startswith("CLOUD_RELATIONAL11_") for line in after[:audit_index]):
        raise ValueError("relational11 export/state audit phases out of order")
    closed = [line.split("\t")[1:] for line in after if line.startswith("CLOUD_RELATIONAL11_CLOSED\t")]
    if closed != [[r["name"], "0", "0"] for r in expected]:
        raise ValueError("relational11 export hypotheses/free variables missing or nonempty")
    counts = {"AXIOM": 3, "DEFINITION": int(match[1]), "REWRITE": 34}
    terms = {kind: [] for kind in counts}
    for line in after:
        if line.startswith("CLOUD_RELATIONAL11_TERM\t"):
            _, kind, index, hypotheses, free, encoded = line.split("\t")
            if kind not in counts or int(index) != len(terms[kind]) or int(hypotheses) != 0 or int(free) < 0:
                raise ValueError("invalid relational11 theorem ledger")
            terms[kind].append({"free_variables": int(free), "conclusion_encoding": hol_evidence.decode_hex(encoded)})
    if any(len(terms[k]) != n for k, n in counts.items()):
        raise ValueError("incomplete relational11 state ledger")
    if (terms["AXIOM"] != prior["terms"]["AXIOM"] or terms["REWRITE"] != prior["terms"]["REWRITE"] or
            terms["DEFINITION"][int(match[2]):] != prior["terms"]["DEFINITION"]):
        raise ValueError("relational11 changed ordered prior axioms/rewrites/definition tail")
    state = {marker: hol_evidence.registry_rows(after, marker, marker.endswith("_TYPE"))
             for marker in ("CLOUD_RELATIONAL11_TYPE", "CLOUD_RELATIONAL11_CONSTANT")}
    for kind in ("TYPE", "CONSTANT"):
        old_rows = {tuple(row[1:]) for row in prior["state"]["CLOUD_BASE64_" + kind]}
        if not old_rows <= {tuple(row[1:]) for row in state["CLOUD_RELATIONAL11_" + kind]}:
            raise ValueError("relational11 changed prior type/constant registry")
    return {"exports": expected, "state": state, "terms": terms,
            "new_definitions_observed": int(match[2]), "embedded_base64": prior}


def relational11_recipe(prefix, core, foundation, checker_build, base32_build, prior, build, core_result, catalog, units):
    stdlib = Path(core_result["stdlib"])
    dirs = {k: Path(v) for k, v in core_result["package_dirs"].items()}
    ocamlc = prefix / "bin/ocamlc"
    include = ["-I", str(stdlib), "-I", str(stdlib / "unix"), "-I", str(dirs["zarith"]),
               "-I", str(core), "-I", str(foundation), "-I", str(checker_build), "-I", str(base32_build),
               "-I", str(prior), "-I", str(build)]
    pp = shlex.join([str(prefix / "bin/camlp5r"), "-I", str(dirs["camlp5"]), "pa_lexer.cmo", "pa_extend.cmo", "q_MLast.cmo", "-I", str(core), "pa_j.cmo"])
    rows = []
    def add(label, command, outputs, seconds=90):
        rows.append({"label": label, "command": [str(x) for x in command], "outputs": [str(x) for x in outputs], "seconds": seconds})
    def compile(unit, opens, preprocess=True):
        name = unit.lower()
        cmd = [ocamlc, "-w", "-a", *include]
        for opened in opens:
            cmd += ["-open", opened]
        if preprocess:
            cmd += ["-pp", pp]
        add("compile_" + unit, cmd + ["-c", name + ".ml", "-o", name + ".cmo"], [build / (name + ".cmo"), build / (name + ".cmi")])
    compile("Relational11_prestate", [], False)
    # Fresh fixed namespace; each source supplies its explicit project opens.
    # This is not a claim to recover unavailable historical compiler argv.
    opens = ["Hol_loader", "Hol_fast"]
    for unit in units:
        compile(unit, opens)
    compile("Native_relational11_export_audit", [])
    compile("Relational11_ledger", [])
    old_link = next(r["command"] for r in base64.base64_recipe(prefix, core, foundation, checker_build,
        base32_build, prior, core_result, catalog["load_order"][:17], catalog["load_order"][22:54],
        catalog["load_order"][54:118]) if r["label"] == "link")
    objects = old_link[old_link.index("zarith.cma") + 1:-2]
    if not objects or not all(p.endswith(".cmo") and Path(p).is_absolute() for p in objects):
        raise ValueError("unexpected prior object-link recipe")
    objects += [str(build / "relational11_prestate.cmo")]
    objects += [str(build / (u.lower() + ".cmo")) for u in units]
    objects += [str(build / "native_relational11_export_audit.cmo"), str(build / "relational11_ledger.cmo")]
    add("link", [ocamlc, *include, "unix.cma", "zarith.cma", *objects, "-o", "relational11.byte"], [build / "relational11.byte"])
    add("objinfo", [prefix / "bin/ocamlobjinfo", build / "relational11.byte"], [], 30)
    add("relational11_replay", [prefix / "bin/ocamlrun", build / "relational11.byte"], [], 480)
    return rows


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for name in ("prefix", "core-build", "foundation-build", "checker5-build", "base32-build", "base64-build", "build-dir", "evidence"):
        ap.add_argument("--" + name, type=Path, required=True)
    ap.add_argument("--execute", action="store_true", required=True)
    args = ap.parse_args()
    cloud = Path(__file__).parent
    prefix = args.prefix.resolve(strict=True)
    core = args.core_build.resolve(strict=True)
    foundation = args.foundation_build.resolve(strict=True)
    checker_build = args.checker5_build.resolve(strict=True)
    base32_build = args.base32_build.resolve(strict=True)
    prior = args.base64_build.resolve(strict=True)
    build = args.build_dir.resolve()
    if build.exists():
        raise FileExistsError("fresh relational11 build required")
    previous, previous_ledger, _ = verify_predecessor(core, prefix, foundation, checker_build, base32_build, prior)
    core_result = json.loads((core / "bootstrap-result.json").read_text())
    catalog, units, sources, expected, provenance = source_contract(cloud)
    os.environ.update(PATH=str(prefix / "bin") + os.pathsep + os.environ["PATH"], OCAMLLIB=str(prefix / "lib/ocaml"),
                      OCAMLPATH=str(prefix / "lib"), CAML_LD_LIBRARY_PATH=str(prefix / "lib/stublibs"), HOLLIGHT_DIR=str(core))
    for name in ("OCAMLPARAM", "OCAMLRUNPARAM", "OCAML_TOPLEVEL_PATH", "CAML_DEBUG_FILE"):
        os.environ.pop(name, None)
    build.mkdir(parents=True)
    for name, source in sources.items():
        (build / name).write_bytes(source.read_bytes())
    inputs = dict(previous["inputs"])
    for path in [Path(__file__), Path(base64_review.__file__), prior / "base64-result.json", prior / "base64-ledger.json",
                 *provenance, *sources.values(), *[build / n for n in sources]]:
        inputs[str(path.resolve())] = linux_job.sha(path)
    result = {"status": "not_passed", "full_port_complete": False, "port_proof_acceptance": False,
              "historical_registry_identity_claimed": False, "baseline_project_units_replayed_if_passed": 129,
              "historical_mathematical_compile_argv_recovered": False,
              "fresh_mathematical_compiler_opens": ["Hol_loader", "Hol_fast"],
              "core_build": str(core), "foundation_build": str(foundation), "checker5_build": str(checker_build),
              "base32_build": str(base32_build), "base64_build": str(prior), "prefix": str(prefix),
              "base64_result_sha256": BASE64_RESULT_SHA, "base64_ledger_sha256": BASE64_LEDGER_SHA,
              "expected_export_ledger_sha256": LEDGER_SHA, "inputs": inputs, "commands": [],
              "scope": "11 selected relational mathematical units after exact prefix118; not registry446 or stage2"}
    linux_job.exclusive_json(build / "inputs.json", result)
    try:
        attempts = {}
        for row in relational11_recipe(prefix, core, foundation, checker_build, base32_build, prior, build, core_result, catalog, units):
            if any(linux_job.sha(path) != digest for path, digest in inputs.items()):
                raise ValueError("changed pinned input before " + row["label"])
            outputs = [Path(p) for p in row["outputs"]]
            attempt, receipt = linux_job.run(row["command"], build, args.evidence, list(inputs), outputs,
                                            row["seconds"], 1024 ** 3, 7 * 1024 ** 3)
            result["commands"].append(hol_evidence.command_record(row["label"], attempt, receipt))
            if receipt["status"] != "command_passed_not_proof_accepted":
                raise RuntimeError(row["label"] + " failed: " + str(attempt))
            for path in outputs:
                inputs[str(path)] = linux_job.sha(path)
            attempts[row["label"]] = attempt
        attempt = attempts["relational11_replay"]
        prior_base32 = previous_ledger["embedded_base32"]
        ledger = audit_log((attempt / "command.log").read_text(), expected, previous_ledger["exports"], prior_base32["exports"],
                           prior_base32["embedded_checker5"]["exports"], prior_base32["embedded_checker5"]["embedded_foundation"]["exports"])
        if ledger["embedded_base64"] != previous_ledger:
            raise ValueError("same-process prior base64 ledger differs from actual accepted predecessor")
        linux_job.exclusive_json(build / "relational11-ledger.json", ledger)
        result.update(status="fresh_relational11_exact22_exports_and_state_extension_passed", replay_attempt=str(attempt),
                      objinfo_attempt=str(attempts["objinfo"]), ledger_sha256=linux_job.sha(build / "relational11-ledger.json"))
    except BaseException:
        result["exception"] = traceback.format_exc()
        raise
    finally:
        linux_job.exclusive_json(build / "relational11-result.json", result)


if __name__ == "__main__":
    main()
