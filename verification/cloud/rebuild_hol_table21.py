#!/usr/bin/env python3
"""Fresh table21 replay of exact sources and 122 historical exported statements.

The first 18 compiler namespaces retain available original frontend opens in
original order, omitting unavailable interfaces; they are explicitly reconstructed.
The last three preserve their recorded ordered opens. No extra support objects
are linked, and all actual predecessor receipts must validate before any build.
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
import rebuild_hol_relational11 as relational
import review_hol_relational11 as relational_review

LEDGER_SHA = "5a284d3853e66628584236f110152c09a1c4c9232fba6f1e866b10adfbeb3563"
OLD_AUDITOR_SHA = "a6f4a1e5c856c15d84f25834facfe36a097c89857fc42633163e7145cd3cd999"
PRESTATE_SHA = "d80a901ea5628406a3d49a89ab6808284b35c878ab14c6cf7091cc3d67a93f4f"
AUDITOR_SHA = "66f1ae266c1d5aaef69e5e6882ba916b0e81fbb17c5c931f39394a775d3c6a37"
AUDIT_MARKER = "[NATIVE TABLE21 EXPORT AUDIT PASS] closed_exports=122 exactly_three_source_axioms=true"
SELECTION_SHA = "2e07f6f78913ae6273521ab67a42bd5ff5de22df197068e94f944c8f000212dc"
RELATIONAL11_RESULT_SHA = "bb29b68faff2ea4d4ab87fa3ec37aeb3e0d080e4cc76490f3e3deb60d6edcc62"
RELATIONAL11_LEDGER_SHA = "fc7cad211f9370089fe071554d51b6f2aa27e8b21875b0de618421aa971a5762"
PREDECESSOR_REVIEW_SHA = "344a48f742c27ba601bdfe03467e398f457d2f3ba60121c24bd26476aba6e2cb"


def verify_predecessor(core, prefix, foundation, checker, base32, base64, prior):
    for path, digest in ((prior / "relational11-result.json", RELATIONAL11_RESULT_SHA),
                         (prior / "relational11-ledger.json", RELATIONAL11_LEDGER_SHA),
                         (Path(relational_review.__file__), PREDECESSOR_REVIEW_SHA)):
        if linux_job.sha(path) != digest:
            raise ValueError("wrong actual relational11 predecessor identity: " + str(path))
    return relational_review.verify_relational11_result(core, prefix, foundation, checker, base32, base64, prior)


def source_contract(cloud):
    repo = cloud.parent.parent
    logs = repo / "verification/logs"
    catalog, prior_units, _, _, _ = relational.source_contract(cloud)
    selection_path = logs / "hol-native-table21-selection-v1.json"
    ledger_path = logs / "hol-native-table21-export-ledger-v1.json"
    auditor = logs / "hol-native-table21-export-audit-v1.ml"
    for path, expected_hash in ((selection_path, SELECTION_SHA), (ledger_path, LEDGER_SHA),
                               (auditor, OLD_AUDITOR_SHA), (cloud / "table21_prestate.ml", PRESTATE_SHA),
                               (cloud / "table21_ledger.ml", AUDITOR_SHA)):
        if linux_job.sha(path) != expected_hash:
            raise ValueError("changed table21 source/audit contract: " + str(path))
    selection = json.loads(selection_path.read_text())
    units = selection["topological_order"]
    records = {row["unit"]: row for row in selection["records"]}
    if len(units) != 21 or len(set(units)) != 21 or set(records) != set(units):
        raise ValueError("wrong table21 selected source order")
    if selection["native_baseline_units"] != 199 or selection["expected_new_baseline_units"] != 223:
        raise ValueError("wrong historical table21 cohort position")
    expected = json.loads(ledger_path.read_text())
    if len(expected) != 122 or {row["name"].split(".", 1)[0] for row in expected} != set(units):
        raise ValueError("table21 exact export/source scope differs")
    original_order = catalog["load_order"]
    catalog_rows = {row["unit"]: row for row in catalog["rows"]}
    available = set(original_order[:118]) | set(prior_units) | {"Hol_loader", "Hol_fast"}
    sources = {}
    compile_opens = {}
    provenance = [selection_path, ledger_path, auditor]
    for position, unit in enumerate(units):
        row = records[unit]
        source = repo / "hol-light" / (unit.lower() + ".ml")
        if linux_job.sha(source) != row["source_sha256"]:
            raise ValueError("wrong exact table21 source: " + unit)
        dependencies = {name for name in row["descriptor"]["required_initializers"] if not name.startswith("Stdlib")}
        if not dependencies <= available or not set(row["source_open_dependencies"]) <= available:
            raise ValueError("table21 dependency outside accepted prefix/order: " + unit)
        receipt_path = logs / Path(row["original_receipt"]).name
        if linux_job.sha(receipt_path) != row["original_receipt_sha256"]:
            raise ValueError("changed original table21 source receipt: " + unit)
        provenance.append(receipt_path)
        if position < 18:
            if unit not in catalog_rows or catalog_rows[unit]["artifacts"]["ml"]["sha256"] != row["source_sha256"]:
                raise ValueError("table21 selected source differs from original catalog")
            index = original_order.index(unit)
            # Retain the relative order of available original opens; this is a
            # reconstructed namespace, not the complete historical compile argv.
            compile_opens[unit] = ["Hol_loader", "Hol_fast", "Con_leche"] + [
                opened for opened in original_order[22:index] if opened in available]
        elif unit == "Source_table_field_laws":
            opens = row["historical_compiler_open_dependencies"]
            if opens != ["Hol_loader", "Hol_fast", "Con_leche", "Source_projection_fields",
                         "Source_projection_types", "Source_table_flatten", "Source_table_records"]:
                raise ValueError("wrong recorded table field-laws compiler opens")
            compile_opens[unit] = opens
        else:
            original_receipt = json.loads(receipt_path.read_text())
            compilations = original_receipt["fresh_compilations"]
            if len(compilations) != 1 or compilations[0]["unit"] != unit:
                raise ValueError("wrong final table proof compile receipt")
            command = compilations[0]["command"]
            opens = [command[index + 1] for index, arg in enumerate(command) if arg == "-open"]
            if opens != ["Hol_loader", "Hol_fast"]:
                raise ValueError("wrong recorded final table proof compiler opens")
            compile_opens[unit] = opens
        if not set(compile_opens[unit]) <= available:
            raise ValueError("table21 compile scope requires unavailable interface")
        sources[source.name] = source
        available.add(unit)
    sources["native_table21_export_audit.ml"] = auditor
    for name in ("table21_prestate.ml", "table21_ledger.ml"):
        sources[name] = cloud / name
    return catalog, prior_units, units, sources, expected, provenance, compile_opens


def audit_log(text, expected, previous_ledger):
    lines = text.splitlines()
    ends = [i for i, line in enumerate(lines) if line.startswith("CLOUD_RELATIONAL11_PASS ")]
    if len(ends) != 1:
        raise ValueError("missing/repeated embedded relational11 replay")
    split = ends[0] + 1
    if any(line.startswith(("CLOUD_TABLE21", "[NATIVE TABLE21")) for line in lines[:split]):
        raise ValueError("table21 audit precedes prior replay completion")
    old_base64 = previous_ledger["embedded_base64"]
    old_base32 = old_base64["embedded_base32"]
    prior = relational.audit_log("\n".join(lines[:split]), previous_ledger["exports"], old_base64["exports"],
        old_base32["exports"], old_base32["embedded_checker5"]["exports"],
        old_base32["embedded_checker5"]["embedded_foundation"]["exports"])
    if prior != previous_ledger:
        raise ValueError("same-process relational11 differs from accepted predecessor")
    after = lines[split:]
    for bad in ("Fatal error:", "Error in included file", "Exception:"):
        if bad in text:
            raise ValueError("runtime failure marker")
    final = [line for line in after if line.startswith("CLOUD_TABLE21_PASS ")]
    if len(final) != 1 or not after or after[-1] != final[0] or after.count(AUDIT_MARKER) != 1:
        raise ValueError("missing/repeated/nonfinal table21 pass marker")
    match = re.fullmatch(r"CLOUD_TABLE21_PASS exports=122 axioms=3 definitions=(\d+) rewrites=34 new_definitions=(\d+)", final[0])
    if not match or int(match[1]) - int(match[2]) != len(prior["terms"]["DEFINITION"]):
        raise ValueError("invalid measured table21 definition delta")
    exports = [line.removeprefix("[NATIVE TABLE21 EXPORT] ").split() for line in after if line.startswith("[NATIVE TABLE21 EXPORT] ")]
    if len(expected) != 122 or len({r["name"] for r in expected}) != 122 or exports != [[r["name"], r["conclusion_hex"]] for r in expected]:
        raise ValueError("table21 exact export names/order/statements differ")
    audit_index = after.index(AUDIT_MARKER)
    if any(line.startswith("[NATIVE TABLE21 EXPORT] ") for line in after[audit_index:]) or any(line.startswith("CLOUD_TABLE21_") for line in after[:audit_index]):
        raise ValueError("table21 export/state audit phases out of order")
    closed = [line.split("\t")[1:] for line in after if line.startswith("CLOUD_TABLE21_CLOSED\t")]
    if closed != [[r["name"], "0", "0"] for r in expected]:
        raise ValueError("table21 export hypotheses/free variables missing or nonempty")
    counts = {"AXIOM": 3, "DEFINITION": int(match[1]), "REWRITE": 34}
    terms = {kind: [] for kind in counts}
    for line in after:
        if line.startswith("CLOUD_TABLE21_TERM\t"):
            _, kind, index, hypotheses, free, encoded = line.split("\t")
            if kind not in counts or int(index) != len(terms[kind]) or int(hypotheses) != 0 or int(free) < 0:
                raise ValueError("invalid table21 theorem ledger")
            terms[kind].append({"free_variables": int(free), "conclusion_encoding": hol_evidence.decode_hex(encoded)})
    if any(len(terms[k]) != n for k, n in counts.items()):
        raise ValueError("incomplete table21 state ledger")
    if (terms["AXIOM"] != prior["terms"]["AXIOM"] or terms["REWRITE"] != prior["terms"]["REWRITE"] or
            terms["DEFINITION"][int(match[2]):] != prior["terms"]["DEFINITION"]):
        raise ValueError("table21 changed ordered prior axioms/rewrites/definition tail")
    state = {marker: hol_evidence.registry_rows(after, marker, marker.endswith("_TYPE"))
             for marker in ("CLOUD_TABLE21_TYPE", "CLOUD_TABLE21_CONSTANT")}
    for kind in ("TYPE", "CONSTANT"):
        old_rows = {tuple(row[1:]) for row in prior["state"]["CLOUD_RELATIONAL11_" + kind]}
        if not old_rows <= {tuple(row[1:]) for row in state["CLOUD_TABLE21_" + kind]}:
            raise ValueError("table21 changed prior type/constant registry")
    return {"exports": expected, "state": state, "terms": terms,
            "new_definitions_observed": int(match[2]), "embedded_relational11": prior}


def table21_recipe(prefix, core, foundation, checker_build, base32_build, base64_build, prior, build,
                   core_result, catalog, prior_units, units, compile_opens):
    stdlib = Path(core_result["stdlib"])
    dirs = {k: Path(v) for k, v in core_result["package_dirs"].items()}
    ocamlc = prefix / "bin/ocamlc"
    include = ["-I", str(stdlib), "-I", str(stdlib / "unix"), "-I", str(dirs["zarith"]),
               "-I", str(core), "-I", str(foundation), "-I", str(checker_build), "-I", str(base32_build),
               "-I", str(base64_build), "-I", str(prior), "-I", str(build)]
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
    compile("Table21_prestate", [], False)
    for unit in units:
        compile(unit, compile_opens[unit])
    compile("Native_table21_export_audit", [])
    compile("Table21_ledger", [])
    old_link = next(row["command"] for row in relational.relational11_recipe(prefix, core, foundation, checker_build,
        base32_build, base64_build, prior, core_result, catalog, prior_units) if row["label"] == "link")
    objects = old_link[old_link.index("zarith.cma") + 1:-2]
    if not objects or not all(p.endswith(".cmo") and Path(p).is_absolute() for p in objects):
        raise ValueError("unexpected prior object-link recipe")
    objects += [str(build / "table21_prestate.cmo")]
    objects += [str(build / (u.lower() + ".cmo")) for u in units]
    objects += [str(build / "native_table21_export_audit.cmo"), str(build / "table21_ledger.cmo")]
    add("link", [ocamlc, *include, "unix.cma", "zarith.cma", *objects, "-o", "table21.byte"], [build / "table21.byte"])
    add("objinfo", [prefix / "bin/ocamlobjinfo", build / "table21.byte"], [], 30)
    add("table21_replay", [prefix / "bin/ocamlrun", build / "table21.byte"], [], 480)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("prefix", "core-build", "foundation-build", "checker5-build", "base32-build", "base64-build",
                 "relational11-build", "build-dir", "evidence"):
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
    prior = args.relational11_build.resolve(strict=True)
    build = args.build_dir.resolve()
    if build.exists():
        raise FileExistsError("fresh table21 build required")
    previous, previous_ledger, _ = verify_predecessor(core, prefix, foundation, checker, base32, base64, prior)
    core_result = json.loads((core / "bootstrap-result.json").read_text())
    catalog, prior_units, units, sources, expected, provenance, compile_opens = source_contract(cloud)
    os.environ.update(PATH=str(prefix / "bin") + os.pathsep + os.environ["PATH"], OCAMLLIB=str(prefix / "lib/ocaml"),
                      OCAMLPATH=str(prefix / "lib"), CAML_LD_LIBRARY_PATH=str(prefix / "lib/stublibs"), HOLLIGHT_DIR=str(core))
    for name in ("OCAMLPARAM", "OCAMLRUNPARAM", "OCAML_TOPLEVEL_PATH", "CAML_DEBUG_FILE"):
        os.environ.pop(name, None)
    build.mkdir(parents=True)
    for name, source in sources.items():
        (build / name).write_bytes(source.read_bytes())
    inputs = dict(previous["inputs"])
    for path in [Path(__file__), Path(relational_review.__file__), prior / "relational11-result.json", prior / "relational11-ledger.json",
                 *provenance, *sources.values(), *[build / name for name in sources]]:
        inputs[str(path.resolve())] = linux_job.sha(path)
    result = {"status": "not_passed", "full_port_complete": False, "port_proof_acceptance": False,
              "historical_registry_identity_claimed": False, "baseline_project_units_replayed_if_passed": 150,
              "historical_mathematical_compile_argv_recovered": False,
              "fresh_mathematical_compiler_opens": compile_opens,
              "core_build": str(core), "foundation_build": str(foundation), "checker5_build": str(checker),
              "base32_build": str(base32), "base64_build": str(base64), "relational11_build": str(prior), "prefix": str(prefix),
              "relational11_result_sha256": RELATIONAL11_RESULT_SHA, "relational11_ledger_sha256": RELATIONAL11_LEDGER_SHA,
              "expected_export_ledger_sha256": LEDGER_SHA, "inputs": inputs, "commands": [],
              "scope": "21 selected table mathematical units after exact prefix129; not registry446 or stage2"}
    linux_job.exclusive_json(build / "inputs.json", result)
    try:
        attempts = {}
        for row in table21_recipe(prefix, core, foundation, checker, base32, base64, prior, build,
                                  core_result, catalog, prior_units, units, compile_opens):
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
        attempt = attempts["table21_replay"]
        ledger = audit_log((attempt / "command.log").read_text(), expected, previous_ledger)
        linux_job.exclusive_json(build / "table21-ledger.json", ledger)
        result.update(status="fresh_table21_exact122_exports_and_state_extension_passed", replay_attempt=str(attempt),
                      objinfo_attempt=str(attempts["objinfo"]), ledger_sha256=linux_job.sha(build / "table21-ledger.json"))
    except BaseException:
        result["exception"] = traceback.format_exc()
        raise
    finally:
        linux_job.exclusive_json(build / "table21-result.json", result)


if __name__ == "__main__":
    main()
