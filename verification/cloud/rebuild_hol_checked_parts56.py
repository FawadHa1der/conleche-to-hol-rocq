#!/usr/bin/env python3
"""Fresh checked_parts56 replay of exact sources and 250 historical statements.

Compiler namespaces retain available original frontend opens in original order,
explicitly reconstructing scopes with unchanged source-level opens. No extra
support objects are linked. All actual predecessor receipts must validate first.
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
import rebuild_hol_table21 as table
import review_hol_table21 as table_review

LEDGER_SHA = "dee9c85f5de1bff1164fab35c4e2b40371f1aef67145d233533c9321806e09ef"
OLD_AUDITOR_SHA = "ec75e6fc59d2c8b9f66b97c52cc57446bf49929fa94c9073512cb71d33f2a8e6"
PRESTATE_SHA = "d80a901ea5628406a3d49a89ab6808284b35c878ab14c6cf7091cc3d67a93f4f"
AUDITOR_SHA = "bf04918d5ccf2848148fc63f2a83b7d8cfb70b588d499ca622d91b70e4cfe903"
AUDIT_MARKER = "[NATIVE CHECKED PARTS56 EXPORT AUDIT PASS] closed_exports=250 exactly_three_source_axioms=true"
SELECTION_SHA = "0e9b817b13f1498e4a5dbea58f5734803526faf937eb478c7b27623d6ca6a817"
TABLE21_RESULT_SHA = "793bf1c9da007b8fcc544fd570b7783819912d982bd601e30b648c0b14d23016"
TABLE21_LEDGER_SHA = "3cb4e37b18368477de8568d57c42028bd2ae6db79de813e077141938b862b15d"
PREDECESSOR_REVIEW_SHA = "20652971975d623aded70309ac2b53a603ae318bd3ecab6f95263ddf512f16f0"


def verify_predecessor(core, prefix, foundation, checker, base32, base64, relational11, prior):
    for path, digest in ((prior / "table21-result.json", TABLE21_RESULT_SHA),
                         (prior / "table21-ledger.json", TABLE21_LEDGER_SHA),
                         (Path(table_review.__file__), PREDECESSOR_REVIEW_SHA)):
        if linux_job.sha(path) != digest:
            raise ValueError("wrong actual table21 predecessor identity: " + str(path))
    return table_review.verify_table21_result(core, prefix, foundation, checker, base32, base64, relational11, prior)


def source_contract(cloud):
    repo = cloud.parent.parent
    logs = repo / "verification/logs"
    catalog, prior_relational_units, prior_units, _, _, _, prior_scopes = table.source_contract(cloud)
    selection_path = logs / "hol-native-checked-parts56-selection-v1.json"
    ledger_path = logs / "hol-native-checked-parts56-export-ledger-v1.json"
    auditor = logs / "hol-native-checked-parts56-export-audit-v1.ml"
    for path, expected_hash in ((selection_path, SELECTION_SHA), (ledger_path, LEDGER_SHA),
                               (auditor, OLD_AUDITOR_SHA), (cloud / "checked_parts56_prestate.ml", PRESTATE_SHA),
                               (cloud / "checked_parts56_ledger.ml", AUDITOR_SHA)):
        if linux_job.sha(path) != expected_hash:
            raise ValueError("changed checked_parts56 source/audit contract: " + str(path))
    selection = json.loads(selection_path.read_text())
    units = selection["topological_order"]
    records = {row["unit"]: row for row in selection["records"]}
    if len(units) != 56 or len(set(units)) != 56 or set(records) != set(units):
        raise ValueError("wrong checked_parts56 selected source order")
    if selection["native_baseline_units"] != 223 or selection["proof_only_result_units"] != 279 or selection["prospective_with_three_fresh_controls_units"] != 282:
        raise ValueError("wrong historical checked_parts56 cohort position")
    expected = json.loads(ledger_path.read_text())
    if len(expected) != 250 or {row["name"].split(".", 1)[0] for row in expected} != set(units):
        raise ValueError("checked_parts56 exact export/source scope differs")
    original_order = catalog["load_order"]
    catalog_rows = {row["unit"]: row for row in catalog["rows"]}
    available = set(original_order[:118]) | set(prior_units) | set(prior_relational_units) | {"Hol_loader", "Hol_fast"}
    sources = {}
    compile_opens = {}
    provenance = [selection_path, ledger_path, auditor]
    for position, unit in enumerate(units):
        row = records[unit]
        source = repo / "hol-light" / (unit.lower() + ".ml")
        if linux_job.sha(source) != row["source_sha256"]:
            raise ValueError("wrong exact checked_parts56 source: " + unit)
        dependencies = {name for name in row["descriptor"]["required_initializers"] if not name.startswith("Stdlib")}
        if not dependencies <= available or not set(row["source_open_dependencies"]) <= available:
            raise ValueError("checked_parts56 dependency outside accepted prefix/order: " + unit)
        receipt_path = logs / Path(row["original_receipt"]).name
        if linux_job.sha(receipt_path) != row["original_receipt_sha256"]:
            raise ValueError("changed original checked_parts56 source receipt: " + unit)
        provenance.append(receipt_path)
        if unit not in catalog_rows or catalog_rows[unit]["artifacts"]["ml"]["sha256"] != row["source_sha256"]:
            raise ValueError("checked_parts56 selected source differs from original catalog")
        index = original_order.index(unit)
        # Reconstruct the scope by retaining only available original opens.
        # Source-level opens remain unchanged; original argv identity is false.
        compile_opens[unit] = ["Hol_loader", "Hol_fast", "Con_leche"] + [
            opened for opened in original_order[22:index] if opened in available]
        if not set(compile_opens[unit]) <= available:
            raise ValueError("checked_parts56 compile scope requires unavailable interface")
        sources[source.name] = source
        available.add(unit)
    sources["native_checked_parts56_export_audit.ml"] = auditor
    for name in ("checked_parts56_prestate.ml", "checked_parts56_ledger.ml"):
        sources[name] = cloud / name
    return catalog, prior_relational_units, prior_units, prior_scopes, units, sources, expected, provenance, compile_opens


def audit_log(text, expected, previous_ledger):
    lines = text.splitlines()
    ends = [i for i, line in enumerate(lines) if line.startswith("CLOUD_TABLE21_PASS ")]
    if len(ends) != 1:
        raise ValueError("missing/repeated embedded table21 replay")
    split = ends[0] + 1
    if any(line.startswith(("CLOUD_CHECKED_PARTS56", "[NATIVE CHECKED PARTS56")) for line in lines[:split]):
        raise ValueError("checked_parts56 audit precedes prior replay completion")
    prior = table.audit_log("\n".join(lines[:split]), previous_ledger["exports"], previous_ledger["embedded_relational11"])
    if prior != previous_ledger:
        raise ValueError("same-process table21 differs from accepted predecessor")
    after = lines[split:]
    for bad in ("Fatal error:", "Error in included file", "Exception:"):
        if bad in text:
            raise ValueError("runtime failure marker")
    final = [line for line in after if line.startswith("CLOUD_CHECKED_PARTS56_PASS ")]
    if len(final) != 1 or not after or after[-1] != final[0] or after.count(AUDIT_MARKER) != 1:
        raise ValueError("missing/repeated/nonfinal checked_parts56 pass marker")
    match = re.fullmatch(r"CLOUD_CHECKED_PARTS56_PASS exports=250 axioms=3 definitions=(\d+) rewrites=34 new_definitions=(\d+)", final[0])
    if not match or int(match[1]) - int(match[2]) != len(prior["terms"]["DEFINITION"]):
        raise ValueError("invalid measured checked_parts56 definition delta")
    exports = [line.removeprefix("[NATIVE CHECKED PARTS56 EXPORT] ").split() for line in after if line.startswith("[NATIVE CHECKED PARTS56 EXPORT] ")]
    if len(expected) != 250 or len({r["name"] for r in expected}) != 250 or exports != [[r["name"], r["conclusion_hex"]] for r in expected]:
        raise ValueError("checked_parts56 exact export names/order/statements differ")
    audit_index = after.index(AUDIT_MARKER)
    if any(line.startswith("[NATIVE CHECKED PARTS56 EXPORT] ") for line in after[audit_index:]) or any(line.startswith("CLOUD_CHECKED_PARTS56_") for line in after[:audit_index]):
        raise ValueError("checked_parts56 export/state audit phases out of order")
    closed = [line.split("\t")[1:] for line in after if line.startswith("CLOUD_CHECKED_PARTS56_CLOSED\t")]
    if closed != [[r["name"], "0", "0"] for r in expected]:
        raise ValueError("checked_parts56 export hypotheses/free variables missing or nonempty")
    counts = {"AXIOM": 3, "DEFINITION": int(match[1]), "REWRITE": 34}
    terms = {kind: [] for kind in counts}
    for line in after:
        if line.startswith("CLOUD_CHECKED_PARTS56_TERM\t"):
            _, kind, index, hypotheses, free, encoded = line.split("\t")
            if kind not in counts or int(index) != len(terms[kind]) or int(hypotheses) != 0 or int(free) < 0:
                raise ValueError("invalid checked_parts56 theorem ledger")
            terms[kind].append({"free_variables": int(free), "conclusion_encoding": hol_evidence.decode_hex(encoded)})
    if any(len(terms[k]) != n for k, n in counts.items()):
        raise ValueError("incomplete checked_parts56 state ledger")
    if (terms["AXIOM"] != prior["terms"]["AXIOM"] or terms["REWRITE"] != prior["terms"]["REWRITE"] or
            terms["DEFINITION"][int(match[2]):] != prior["terms"]["DEFINITION"]):
        raise ValueError("checked_parts56 changed ordered prior axioms/rewrites/definition tail")
    state = {marker: hol_evidence.registry_rows(after, marker, marker.endswith("_TYPE"))
             for marker in ("CLOUD_CHECKED_PARTS56_TYPE", "CLOUD_CHECKED_PARTS56_CONSTANT")}
    for kind in ("TYPE", "CONSTANT"):
        old_rows = {tuple(row[1:]) for row in prior["state"]["CLOUD_TABLE21_" + kind]}
        if not old_rows <= {tuple(row[1:]) for row in state["CLOUD_CHECKED_PARTS56_" + kind]}:
            raise ValueError("checked_parts56 changed prior type/constant registry")
    return {"exports": expected, "state": state, "terms": terms,
            "new_definitions_observed": int(match[2]), "embedded_table21": prior}


def checked_parts56_recipe(prefix, core, foundation, checker_build, base32_build, base64_build, relational11, prior, build,
                           core_result, catalog, prior_relational_units, prior_units, prior_scopes, units, compile_opens):
    stdlib = Path(core_result["stdlib"])
    dirs = {k: Path(v) for k, v in core_result["package_dirs"].items()}
    ocamlc = prefix / "bin/ocamlc"
    include = ["-I", str(stdlib), "-I", str(stdlib / "unix"), "-I", str(dirs["zarith"]),
               "-I", str(core), "-I", str(foundation), "-I", str(checker_build), "-I", str(base32_build),
               "-I", str(base64_build), "-I", str(relational11), "-I", str(prior), "-I", str(build)]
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
    compile("Checked_parts56_prestate", [], False)
    for unit in units:
        compile(unit, compile_opens[unit])
    compile("Native_checked_parts56_export_audit", [])
    compile("Checked_parts56_ledger", [])
    old_link = next(row["command"] for row in table.table21_recipe(prefix, core, foundation, checker_build,
        base32_build, base64_build, relational11, prior, core_result, catalog, prior_relational_units, prior_units, prior_scopes)
        if row["label"] == "link")
    objects = old_link[old_link.index("zarith.cma") + 1:-2]
    if not objects or not all(p.endswith(".cmo") and Path(p).is_absolute() for p in objects):
        raise ValueError("unexpected prior object-link recipe")
    objects += [str(build / "checked_parts56_prestate.cmo")]
    objects += [str(build / (u.lower() + ".cmo")) for u in units]
    objects += [str(build / "native_checked_parts56_export_audit.cmo"), str(build / "checked_parts56_ledger.cmo")]
    add("link", [ocamlc, *include, "unix.cma", "zarith.cma", *objects, "-o", "checked_parts56.byte"], [build / "checked_parts56.byte"])
    add("objinfo", [prefix / "bin/ocamlobjinfo", build / "checked_parts56.byte"], [], 30)
    add("checked_parts56_replay", [prefix / "bin/ocamlrun", build / "checked_parts56.byte"], [], 600)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("prefix", "core-build", "foundation-build", "checker5-build", "base32-build", "base64-build",
                 "relational11-build", "table21-build", "build-dir", "evidence"):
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
    prior = args.table21_build.resolve(strict=True)
    build = args.build_dir.resolve()
    if build.exists():
        raise FileExistsError("fresh checked_parts56 build required")
    previous, previous_ledger, _ = verify_predecessor(core, prefix, foundation, checker, base32, base64, relational11, prior)
    core_result = json.loads((core / "bootstrap-result.json").read_text())
    catalog, prior_relational_units, prior_units, prior_scopes, units, sources, expected, provenance, compile_opens = source_contract(cloud)
    os.environ.update(PATH=str(prefix / "bin") + os.pathsep + os.environ["PATH"], OCAMLLIB=str(prefix / "lib/ocaml"),
                      OCAMLPATH=str(prefix / "lib"), CAML_LD_LIBRARY_PATH=str(prefix / "lib/stublibs"), HOLLIGHT_DIR=str(core))
    for name in ("OCAMLPARAM", "OCAMLRUNPARAM", "OCAML_TOPLEVEL_PATH", "CAML_DEBUG_FILE"):
        os.environ.pop(name, None)
    build.mkdir(parents=True)
    for name, source in sources.items():
        (build / name).write_bytes(source.read_bytes())
    inputs = dict(previous["inputs"])
    for path in [Path(__file__), Path(table_review.__file__), prior / "table21-result.json", prior / "table21-ledger.json",
                 *provenance, *sources.values(), *[build / name for name in sources]]:
        inputs[str(path.resolve())] = linux_job.sha(path)
    result = {"status": "not_passed", "full_port_complete": False, "port_proof_acceptance": False,
              "historical_registry_identity_claimed": False, "baseline_project_units_replayed_if_passed": 206,
              "historical_mathematical_compile_argv_recovered": False,
              "fresh_mathematical_compiler_opens": compile_opens,
              "core_build": str(core), "foundation_build": str(foundation), "checker5_build": str(checker),
              "base32_build": str(base32), "base64_build": str(base64), "relational11_build": str(relational11), "table21_build": str(prior), "prefix": str(prefix),
              "table21_result_sha256": TABLE21_RESULT_SHA, "table21_ledger_sha256": TABLE21_LEDGER_SHA,
              "expected_export_ledger_sha256": LEDGER_SHA, "inputs": inputs, "commands": [],
              "scope": "56 selected checked-parts mathematical units after exact prefix150; not registry446 or stage2"}
    linux_job.exclusive_json(build / "inputs.json", result)
    try:
        attempts = {}
        for row in checked_parts56_recipe(prefix, core, foundation, checker, base32, base64, relational11, prior, build,
            core_result, catalog, prior_relational_units, prior_units, prior_scopes, units, compile_opens):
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
        attempt = attempts["checked_parts56_replay"]
        ledger = audit_log((attempt / "command.log").read_text(), expected, previous_ledger)
        linux_job.exclusive_json(build / "checked_parts56-ledger.json", ledger)
        result.update(status="fresh_checked_parts56_exact250_exports_and_state_extension_passed", replay_attempt=str(attempt),
                      objinfo_attempt=str(attempts["objinfo"]), ledger_sha256=linux_job.sha(build / "checked_parts56-ledger.json"))
    except BaseException:
        result["exception"] = traceback.format_exc()
        raise
    finally:
        linux_job.exclusive_json(build / "checked_parts56-result.json", result)


if __name__ == "__main__":
    main()
