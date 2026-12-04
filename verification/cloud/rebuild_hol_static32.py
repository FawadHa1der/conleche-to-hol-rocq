#!/usr/bin/env python3
"""Fresh exact static32 replay after audited checked_parts4 mathematical prefix210.

Preserve all32 source bodies and137 historical statements. Reconstruct compiler
namespaces using available original frontend opens in original order; no extra
support objects are compiled or linked and historical argv identity is unclaimed.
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
import rebuild_hol_checked_parts4_v2 as four
import review_hol_checked_parts4 as four_review

LEDGER_SHA = "a3d9d9a5c96f8369596721bd8abd87b1c6f35e4f53064f3178d9cddf5c0ed042"
OLD_AUDITOR_SHA = "783ba6ac411a6f660a1a12817bd6436dcad787a3a601c22ce1986b3b704ac04f"
PRESTATE_SHA = "d80a901ea5628406a3d49a89ab6808284b35c878ab14c6cf7091cc3d67a93f4f"
AUDITOR_SHA = "f9435cbd52a83fb8302eab01222809731e975d565ca2a276ed154362665824ef"
AUDIT_MARKER = "[NATIVE STATIC32 EXPORT AUDIT PASS] closed_exports=137 exactly_three_source_axioms=true"
SELECTION_SHA = "55c2a3af8d0bd62476754df3a44c3ec7e06f855531372b4407d1a72647135601"
PREDECESSOR_REVIEW_SHA = "1324fe0a439fe7f7ac47b3869ddd65bc65de74ec8f34108d028535ba23d2b4a5"
CHECKED_PARTS4_RESULT_SHA = "9440745dedc549d6c48791f71d4bf20732819e299ae91b6933ae151885477e47"
CHECKED_PARTS4_LEDGER_SHA = "9f207d2a7e19e05929d0554216eb75247306d07be7b21044dd7cb910bc73afc0"
PREDECESSOR_ACTUAL_REVIEW_SHA = "5a36b736033c7bdc6fd8e874870ba9fd566952f90a11979314e3948633edbadb"
PREDECESSOR_RUNTIME_RECEIPT_SHA = "73041b92b98686ce75e8cc7c931e230e741cd34d123ab784df9f93e7383bf72d"
RUNTIME_SECONDS = 840


def predecessor_review_path():
    return Path(__file__).parent / "evidence/hol-checked-parts4-v1-review/actual-checked-parts4-review.json"


def verify_predecessor(core, prefix, foundation, checker, base32, base64, relational11, table21, checked_parts56, prior):
    for path, digest in ((prior / "checked_parts4-result.json", CHECKED_PARTS4_RESULT_SHA),
                         (prior / "checked_parts4-ledger.json", CHECKED_PARTS4_LEDGER_SHA),
                         (Path(four_review.__file__), PREDECESSOR_REVIEW_SHA),
                         (predecessor_review_path(), PREDECESSOR_ACTUAL_REVIEW_SHA)):
        if linux_job.sha(path) != digest:
            raise ValueError("wrong actual checked_parts4 predecessor identity: " + str(path))
    result, ledger, receipts = four_review.verify_checked_parts4_result(core, prefix, foundation, checker,
        base32, base64, relational11, table21, checked_parts56, prior)
    if result["commands"][-1]["receipt_sha256"] != PREDECESSOR_RUNTIME_RECEIPT_SHA:
        raise ValueError("wrong actual predecessor timing receipt")
    return result, ledger, receipts


def source_contract(cloud):
    repo = cloud.parent.parent
    logs = repo / "verification/logs"
    prior_contract = four.source_contract(cloud)
    checked_contract, four_units, _, _, _, _ = prior_contract
    catalog, rel_units, table_units, _, checked_units, _, _, _, _ = checked_contract
    selection_path = logs / "hol-native-static32-selection-v1.json"
    ledger_path = logs / "hol-native-static32-warm-attempt1-export-ledger.json"
    auditor = logs / "hol-native-static32-export-audit-v1.ml"
    for path, digest in ((selection_path, SELECTION_SHA), (ledger_path, LEDGER_SHA), (auditor, OLD_AUDITOR_SHA),
                         (cloud / "static32_prestate.ml", PRESTATE_SHA), (cloud / "static32_ledger.ml", AUDITOR_SHA)):
        if linux_job.sha(path) != digest:
            raise ValueError("changed static32 source/audit contract: " + str(path))
    selection = json.loads(selection_path.read_text())
    units = selection["topological_order"]
    records = {row["unit"]: row for row in selection["records"]}
    if len(units) != 32 or len(set(units)) != 32 or set(records) != set(units):
        raise ValueError("wrong static32 source order")
    if (selection["prospective_predecessor_baseline_units"] != 289 or
            selection["prospective_with_three_controls_units"] != 324 or selection["exports"] != 137 or
            selection["array_units"] != 31 or selection["direct_value_units"] != 1):
        raise ValueError("wrong historical static32 cohort scope")
    expected = json.loads(ledger_path.read_text())
    if len(expected) != 137 or {row["name"].split(".", 1)[0] for row in expected} != set(units):
        raise ValueError("wrong static32 exact export/source scope")
    original_order = catalog["load_order"]
    catalog_rows = {row["unit"]: row for row in catalog["rows"]}
    available = set(original_order[:118] + rel_units + table_units + checked_units + four_units) | {"Hol_loader", "Hol_fast"}
    sources, scopes = {}, {}
    provenance = [selection_path, ledger_path, auditor]
    for unit in units:
        row = records[unit]
        source = repo / "hol-light" / (unit.lower() + ".ml")
        if linux_job.sha(source) != row["source_sha256"]:
            raise ValueError("wrong exact static32 source: " + unit)
        if unit not in catalog_rows or catalog_rows[unit]["artifacts"]["ml"]["sha256"] != row["source_sha256"]:
            raise ValueError("static32 selected source differs from original catalog")
        dependencies = {name for name in row["descriptor"]["required_initializers"] if not name.startswith("Stdlib")}
        if not dependencies <= available or not set(row["source_open_dependencies"]) <= available:
            raise ValueError("static32 dependency outside accepted prefix/order: " + unit)
        receipt_path = logs / Path(row["original_receipt"]).name
        if linux_job.sha(receipt_path) != row["original_receipt_sha256"]:
            raise ValueError("changed original static32 source receipt: " + unit)
        provenance.append(receipt_path)
        index = original_order.index(unit)
        scopes[unit] = ["Hol_loader", "Hol_fast", "Con_leche"] + [
            opened for opened in original_order[22:index] if opened in available]
        if not set(scopes[unit]) <= available:
            raise ValueError("static32 compile scope requires unavailable interface")
        sources[source.name] = source
        available.add(unit)
    sources["native_static32_export_audit.ml"] = auditor
    for name in ("static32_prestate.ml", "static32_ledger.ml"):
        sources[name] = cloud / name
    return prior_contract, units, sources, expected, provenance, scopes


def audit_log(text, expected, previous_ledger):
    lines = text.splitlines()
    ends = [i for i, line in enumerate(lines) if line.startswith("CLOUD_CHECKED_PARTS4_PASS ")]
    if len(ends) != 1:
        raise ValueError("missing/repeated embedded checked_parts4 replay")
    split = ends[0] + 1
    if any(line.startswith(("CLOUD_STATIC32", "[NATIVE STATIC32")) for line in lines[:split]):
        raise ValueError("static32 audit precedes prior replay completion")
    prior = four.audit_log("\n".join(lines[:split]), previous_ledger["exports"], previous_ledger["embedded_checked_parts56"])
    if prior != previous_ledger:
        raise ValueError("same-process checked_parts4 differs from accepted predecessor")
    after = lines[split:]
    for bad in ("Fatal error:", "Error in included file", "Exception:"):
        if bad in text:
            raise ValueError("runtime failure marker")
    final = [line for line in after if line.startswith("CLOUD_STATIC32_PASS ")]
    if len(final) != 1 or not after or after[-1] != final[0] or after.count(AUDIT_MARKER) != 1:
        raise ValueError("missing/repeated/nonfinal static32 pass marker")
    match = re.fullmatch(r"CLOUD_STATIC32_PASS exports=137 axioms=3 definitions=(\d+) rewrites=34 new_definitions=(\d+)", final[0])
    if not match or int(match[1]) - int(match[2]) != len(prior["terms"]["DEFINITION"]):
        raise ValueError("invalid measured static32 definition delta")
    exports = [line.removeprefix("[NATIVE STATIC32 EXPORT] ").split() for line in after if line.startswith("[NATIVE STATIC32 EXPORT] ")]
    if len(expected) != 137 or len({r["name"] for r in expected}) != 137 or exports != [[r["name"], r["conclusion_hex"]] for r in expected]:
        raise ValueError("static32 exact export names/order/statements differ")
    audit_index = after.index(AUDIT_MARKER)
    if any(line.startswith("[NATIVE STATIC32 EXPORT] ") for line in after[audit_index:]) or any(line.startswith("CLOUD_STATIC32_") for line in after[:audit_index]):
        raise ValueError("static32 export/state audit phases out of order")
    closed = [line.split("\t")[1:] for line in after if line.startswith("CLOUD_STATIC32_CLOSED\t")]
    if closed != [[r["name"], "0", "0"] for r in expected]:
        raise ValueError("static32 export hypotheses/free variables missing or nonempty")
    counts = {"AXIOM": 3, "DEFINITION": int(match[1]), "REWRITE": 34}
    terms = {kind: [] for kind in counts}
    for line in after:
        if line.startswith("CLOUD_STATIC32_TERM\t"):
            _, kind, index, hypotheses, free, encoded = line.split("\t")
            if kind not in counts or int(index) != len(terms[kind]) or int(hypotheses) != 0 or int(free) < 0:
                raise ValueError("invalid static32 theorem ledger")
            terms[kind].append({"free_variables": int(free), "conclusion_encoding": hol_evidence.decode_hex(encoded)})
    if any(len(terms[k]) != n for k, n in counts.items()):
        raise ValueError("incomplete static32 state ledger")
    if (terms["AXIOM"] != prior["terms"]["AXIOM"] or terms["REWRITE"] != prior["terms"]["REWRITE"] or
            terms["DEFINITION"][int(match[2]):] != prior["terms"]["DEFINITION"]):
        raise ValueError("static32 changed ordered prior axioms/rewrites/definition tail")
    state = {marker: hol_evidence.registry_rows(after, marker, marker.endswith("_TYPE"))
             for marker in ("CLOUD_STATIC32_TYPE", "CLOUD_STATIC32_CONSTANT")}
    for kind in ("TYPE", "CONSTANT"):
        old_rows = {tuple(row[1:]) for row in prior["state"]["CLOUD_CHECKED_PARTS4_" + kind]}
        if not old_rows <= {tuple(row[1:]) for row in state["CLOUD_STATIC32_" + kind]}:
            raise ValueError("static32 changed prior type/constant registry")
    return {"exports": expected, "state": state, "terms": terms,
            "new_definitions_observed": int(match[2]), "embedded_checked_parts4": prior}


def static32_recipe(prefix, core, foundation, checker_build, base32_build, base64_build, relational11,
                    table21, checked_parts56, prior, build, core_result, prior_contract, units, scopes):
    stdlib = Path(core_result["stdlib"])
    dirs = {key: Path(value) for key, value in core_result["package_dirs"].items()}
    ocamlc = prefix / "bin/ocamlc"
    include = ["-I", str(stdlib), "-I", str(stdlib / "unix"), "-I", str(dirs["zarith"])]
    for path in (core, foundation, checker_build, base32_build, base64_build, relational11, table21, checked_parts56, prior, build):
        include += ["-I", str(path)]
    pp = shlex.join([str(prefix / "bin/camlp5r"), "-I", str(dirs["camlp5"]), "pa_lexer.cmo", "pa_extend.cmo", "q_MLast.cmo", "-I", str(core), "pa_j.cmo"])
    rows = []

    def add(label, command, outputs, seconds=90):
        rows.append({"label": label, "command": [str(x) for x in command], "outputs": [str(x) for x in outputs], "seconds": seconds})

    def compile(unit, opens, preprocess=True):
        name = unit.lower()
        command = [ocamlc, "-w", "-a", *include]
        for opened in opens:
            command += ["-open", opened]
        if preprocess:
            command += ["-pp", pp]
        add("compile_" + unit, command + ["-c", name + ".ml", "-o", name + ".cmo"],
            [build / (name + ".cmo"), build / (name + ".cmi")])

    compile("Static32_prestate", [], False)
    for unit in units:
        compile(unit, scopes[unit])
    compile("Native_static32_export_audit", [])
    compile("Static32_ledger", [])
    checked_contract, four_units, _, _, _, four_scopes = prior_contract
    old_link = next(row["command"] for row in four.checked_parts4_recipe(prefix, core, foundation,
        checker_build, base32_build, base64_build, relational11, table21, checked_parts56, prior,
        core_result, checked_contract, four_units, four_scopes) if row["label"] == "link")
    objects = old_link[old_link.index("zarith.cma") + 1:-2]
    if not objects or not all(path.endswith(".cmo") and Path(path).is_absolute() for path in objects):
        raise ValueError("unexpected prior object-link recipe")
    objects += [str(build / "static32_prestate.cmo")]
    objects += [str(build / (unit.lower() + ".cmo")) for unit in units]
    objects += [str(build / "native_static32_export_audit.cmo"), str(build / "static32_ledger.cmo")]
    add("link", [ocamlc, *include, "unix.cma", "zarith.cma", *objects, "-o", "static32.byte"], [build / "static32.byte"])
    add("objinfo", [prefix / "bin/ocamlobjinfo", build / "static32.byte"], [], 30)
    add("static32_replay", [prefix / "bin/ocamlrun", build / "static32.byte"], [], RUNTIME_SECONDS)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("prefix", "core-build", "foundation-build", "checker5-build", "base32-build", "base64-build",
                 "relational11-build", "table21-build", "checked-parts56-build", "checked-parts4-build", "build-dir", "evidence"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--execute", action="store_true", required=True)
    args = parser.parse_args()
    cloud = Path(__file__).parent
    prefix = args.prefix.resolve(strict=True)
    core = args.core_build.resolve(strict=True)
    foundation = args.foundation_build.resolve(strict=True)
    checker = args.checker5_build.resolve(strict=True)
    base32 = args.base32_build.resolve(strict=True)
    base64 = args.base64_build.resolve(strict=True)
    relational11 = args.relational11_build.resolve(strict=True)
    table21 = args.table21_build.resolve(strict=True)
    checked_parts56 = args.checked_parts56_build.resolve(strict=True)
    prior = args.checked_parts4_build.resolve(strict=True)
    build = args.build_dir.resolve()
    if build.exists():
        raise FileExistsError("fresh static32 build required")
    previous, previous_ledger, _ = verify_predecessor(core, prefix, foundation, checker, base32,
                                                     base64, relational11, table21, checked_parts56, prior)
    core_result = json.loads((core / "bootstrap-result.json").read_text())
    prior_contract, units, sources, expected, provenance, scopes = source_contract(cloud)
    os.environ.update(PATH=str(prefix / "bin") + os.pathsep + os.environ["PATH"], OCAMLLIB=str(prefix / "lib/ocaml"),
                      OCAMLPATH=str(prefix / "lib"), CAML_LD_LIBRARY_PATH=str(prefix / "lib/stublibs"), HOLLIGHT_DIR=str(core))
    for name in ("OCAMLPARAM", "OCAMLRUNPARAM", "OCAML_TOPLEVEL_PATH", "CAML_DEBUG_FILE"):
        os.environ.pop(name, None)
    build.mkdir(parents=True)
    for name, source in sources.items():
        (build / name).write_bytes(source.read_bytes())
    inputs = dict(previous["inputs"])
    for path in [Path(__file__), Path(four_review.__file__), prior / "checked_parts4-result.json",
                 prior / "checked_parts4-ledger.json", predecessor_review_path(), *provenance,
                 *sources.values(), *[build / name for name in sources]]:
        inputs[str(path.resolve())] = linux_job.sha(path)
    result = {"status": "not_passed", "full_port_complete": False, "port_proof_acceptance": False,
              "historical_registry_identity_claimed": False, "baseline_project_units_replayed_if_passed": 242,
              "historical_mathematical_compile_argv_recovered": False,
              "historical_ordered_compiler_opens_recovered": False,
              "fresh_mathematical_compiler_opens": scopes,
              "core_build": str(core), "foundation_build": str(foundation), "checker5_build": str(checker),
              "base32_build": str(base32), "base64_build": str(base64), "relational11_build": str(relational11),
              "table21_build": str(table21), "checked_parts56_build": str(checked_parts56), "checked_parts4_build": str(prior), "prefix": str(prefix),
              "checked_parts4_result_sha256": CHECKED_PARTS4_RESULT_SHA,
              "checked_parts4_ledger_sha256": CHECKED_PARTS4_LEDGER_SHA,
              "checked_parts4_actual_review_sha256": PREDECESSOR_ACTUAL_REVIEW_SHA,
              "checked_parts4_runtime_receipt_sha256": PREDECESSOR_RUNTIME_RECEIPT_SHA,
              "expected_export_ledger_sha256": LEDGER_SHA, "inputs": inputs, "commands": [],
              "scope": "32 selected static mathematical units after exact prefix210; not registry446 or stage2"}
    linux_job.exclusive_json(build / "inputs.json", result)
    try:
        attempts = {}
        for row in static32_recipe(prefix, core, foundation, checker, base32, base64, relational11,
                                   table21, checked_parts56, prior, build, core_result, prior_contract, units, scopes):
            if any(linux_job.sha(path) != digest for path, digest in inputs.items()):
                raise ValueError("changed pinned input before " + row["label"])
            outputs = [Path(path) for path in row["outputs"]]
            attempt, receipt = linux_job.run(row["command"], build, args.evidence, list(inputs), outputs,
                                            row["seconds"], 1024 ** 3, 7 * 1024 ** 3)
            result["commands"].append(hol_evidence.command_record(row["label"], attempt, receipt))
            if receipt["status"] != "command_passed_not_proof_accepted":
                raise RuntimeError(row["label"] + " failed: " + str(attempt))
            for path in outputs:
                inputs[str(path)] = linux_job.sha(path)
            attempts[row["label"]] = attempt
        attempt = attempts["static32_replay"]
        ledger = audit_log((attempt / "command.log").read_text(), expected, previous_ledger)
        linux_job.exclusive_json(build / "static32-ledger.json", ledger)
        result.update(status="fresh_static32_exact137_exports_and_state_extension_passed", replay_attempt=str(attempt),
                      objinfo_attempt=str(attempts["objinfo"]), ledger_sha256=linux_job.sha(build / "static32-ledger.json"))
    except BaseException:
        result["exception"] = traceback.format_exc()
        raise
    finally:
        linux_job.exclusive_json(build / "static32-result.json", result)


if __name__ == "__main__":
    main()

