#!/usr/bin/env python3
"""Checked_parts4 v2 bound to the audited actual checked_parts56 predecessor.

The preserved null-anchor candidate is unchanged. Exact four sources, nine
historical export statements and same-process prior206 replay remain required.
A 720-second cumulative cap is derived from actual predecessor measurements.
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
import rebuild_hol_checked_parts56 as checked
import review_hol_checked_parts56 as checked_review

LEDGER_SHA = "914595fac6c703882dcaca116e9470583b3d6ec4456cdd209b1f19f11dd9a083"
OLD_AUDITOR_SHA = "76e97e454ec85bb00195b80431a198a8763332d2a5ce0825dc7d1e5fa2847e8b"
PRESTATE_SHA = "d80a901ea5628406a3d49a89ab6808284b35c878ab14c6cf7091cc3d67a93f4f"
AUDITOR_SHA = "d1224aa4156162b6b94a0dac36ac23de3657ad7f3cf3ac96f3965ead02885405"
AUDIT_MARKER = "[NATIVE CHECKED PARTS4 EXPORT AUDIT PASS] closed_exports=9 exactly_three_source_axioms=true"
SELECTION_SHA = "08c58752dadb868e3de4f8f4478ad638268d713245ae448a275934f785c3d095"
BUILD_PROPOSAL_SHA = "8060ddeb77e075a44a16e2dde7fc6a7332606d90185ad97d09110f0db8dbecae"
BUILD_RECEIPT_SHA = "67d6a42d43c5c5709c3d26768ef2b786ac32a63df2b2345f93085af5f1e5ecea"
PROJECTION_RECEIPT_SHA = "8f091b0e5e292aa240f2c154921f690e9d081abb887ae1ac0778d73045643ff3"
PREDECESSOR_REVIEW_SHA = "3f28eaab71b2da9de0885cbedf8ef7ed6145dc6efc83b576875d2a83255377d7"
CHECKED_PARTS56_RESULT_SHA = "b55eeb5fc2feee38d27f3228c5a07fb561c489d60ad82556aaa4958a6fa332c5"
CHECKED_PARTS56_LEDGER_SHA = "1ebc5c6443ce5e47ecd06019677807f7ee23ff5084a8c7cf1226babee54e4afb"
RUNTIME_SECONDS = 720
PREDECESSOR_ACTUAL_REVIEW_SHA = "ddae3a8a45a67c3e823ca7aaf8dd99272aa5e45625394c7e93115f4bdf3cb5bd"
PREDECESSOR_RUNTIME_RECEIPT_SHA = "7507124df3e5bd66c0634beddd970a236c3380eea501f50b1218debdc67e4b0d"


def predecessor_review_path():
    return Path(__file__).parent / "evidence/hol-checked-parts56-v1-review/actual-checked-parts56-review.json"


def require_actual_predecessor_contract():
    if any(not isinstance(value, str) or not re.fullmatch(r"[0-9a-f]{64}", value)
           for value in (CHECKED_PARTS56_RESULT_SHA, CHECKED_PARTS56_LEDGER_SHA)):
        raise ValueError("actual checked_parts56 result and ledger anchors are not yet reviewed")
    if type(RUNTIME_SECONDS) is not int or RUNTIME_SECONDS <= 0:
        raise ValueError("measured cumulative checked_parts4 runtime budget is not yet reviewed")


def verify_predecessor(core, prefix, foundation, checker, base32, base64, relational11, table21, prior):
    require_actual_predecessor_contract()
    for path, digest in ((prior / "checked_parts56-result.json", CHECKED_PARTS56_RESULT_SHA),
                         (prior / "checked_parts56-ledger.json", CHECKED_PARTS56_LEDGER_SHA),
                         (Path(checked_review.__file__), PREDECESSOR_REVIEW_SHA),
                         (predecessor_review_path(), PREDECESSOR_ACTUAL_REVIEW_SHA)):
        if linux_job.sha(path) != digest:
            raise ValueError("wrong actual checked_parts56 predecessor identity: " + str(path))
    result, ledger, receipts = checked_review.verify_checked_parts56_result(core, prefix, foundation, checker,
        base32, base64, relational11, table21, prior)
    if result["commands"][-1]["receipt_sha256"] != PREDECESSOR_RUNTIME_RECEIPT_SHA:
        raise ValueError("wrong actual predecessor timing receipt")
    return result, ledger, receipts


def source_contract(cloud):
    repo = cloud.parent.parent
    logs = repo / "verification/logs"
    prior_contract = checked.source_contract(cloud)
    catalog, rel_units, table_units, _, previous_units, _, _, _, _ = prior_contract
    names = {
        "hol-native-checked-parts4-selection-v1.json": SELECTION_SHA,
        "hol-native-checked-parts4-warm-attempt2-export-ledger.json": LEDGER_SHA,
        "hol-native-checked-parts4-export-audit-v1.ml": OLD_AUDITOR_SHA,
        "hol-native-checked-parts3-source-build-proposal-v1.json": BUILD_PROPOSAL_SHA,
        "hol-native-checked-parts3-source-build-attempt2-checkpoint.json": BUILD_RECEIPT_SHA,
        "hol-projection-checked-parts-checkpoint.json": PROJECTION_RECEIPT_SHA,
    }
    for name, digest in names.items():
        if linux_job.sha(logs / name) != digest:
            raise ValueError("changed checked_parts4 source/audit contract: " + name)
    for name, digest in (("checked_parts4_prestate.ml", PRESTATE_SHA), ("checked_parts4_ledger.ml", AUDITOR_SHA)):
        if linux_job.sha(cloud / name) != digest:
            raise ValueError("changed checked_parts4 state auditor: " + name)
    selection = json.loads((logs / "hol-native-checked-parts4-selection-v1.json").read_text())
    units = selection["topological_order"]
    records = {row["unit"]: row for row in selection["records"]}
    if units != ["Source_large_prop_runs", "Source_field_recovery_checks", "Source_sum_ctor_field_checks", "Source_projection_checked_parts"]:
        raise ValueError("wrong checked_parts4 source order")
    if set(records) != set(units) or selection["native_baseline_units"] != 282 or selection["proof_units"] != 4 or selection["exports"] != 9:
        raise ValueError("wrong historical checked_parts4 scope")
    expected = json.loads((logs / "hol-native-checked-parts4-warm-attempt2-export-ledger.json").read_text())
    if len(expected) != 9 or {row["name"].split(".", 1)[0] for row in expected} != set(units):
        raise ValueError("wrong checked_parts4 exact export/source scope")
    proposal = json.loads((logs / "hol-native-checked-parts3-source-build-proposal-v1.json").read_text())
    receipt = json.loads((logs / "hol-native-checked-parts3-source-build-attempt2-checkpoint.json").read_text())
    commands = [row for row in receipt["commands"] if "-c" in row["command"]]
    if len(commands) != 3 or len(proposal["new_sources"]) != 3:
        raise ValueError("wrong recorded checked-parts3 compile scope")
    scopes = {}
    for unit, source, command in zip(units[:3], proposal["new_sources"], commands):
        if source["unit"] != unit or source["command"] != command["command"] or command["exit_code"] != 0 or command["passed"] is not True:
            raise ValueError("historical proposal/compile receipt mismatch")
        if source["source_sha256"] != records[unit]["source_sha256"]:
            raise ValueError("historical compiled source differs from selected source")
        argv = command["command"]
        scopes[unit] = [argv[i + 1] for i, value in enumerate(argv) if value == "-open"]
    projection = json.loads((logs / "hol-projection-checked-parts-checkpoint.json").read_text())
    compiles = projection["fresh_compilations"]
    if len(compiles) != 1 or compiles[0]["unit"] != units[-1] or projection["exit_code"] != 0 or compiles[0]["source_sha256"] != records[units[-1]]["source_sha256"]:
        raise ValueError("wrong historical projection compile receipt")
    argv = compiles[0]["command"]
    scopes[units[-1]] = [argv[i + 1] for i, value in enumerate(argv) if value == "-open"]
    available = set(catalog["load_order"][:118] + rel_units + table_units + previous_units) | {"Hol_loader", "Hol_fast"}
    sources = {}
    for unit in units:
        row = records[unit]
        source = repo / "hol-light" / (unit.lower() + ".ml")
        if linux_job.sha(source) != row["source_sha256"]:
            raise ValueError("wrong exact checked_parts4 source: " + unit)
        dependencies = {name for name in row["descriptor"]["required_initializers"] if not name.startswith("Stdlib")}
        if not dependencies <= available or not set(row["source_open_dependencies"]) <= available or not set(scopes[unit]) <= available:
            raise ValueError("checked_parts4 dependency outside accepted prefix/order: " + unit)
        sources[source.name] = source
        available.add(unit)
    sources["native_checked_parts4_export_audit.ml"] = logs / "hol-native-checked-parts4-export-audit-v1.ml"
    for name in ("checked_parts4_prestate.ml", "checked_parts4_ledger.ml"):
        sources[name] = cloud / name
    return prior_contract, units, sources, expected, [logs / name for name in names], scopes


def audit_log(text, expected, previous_ledger):
    lines = text.splitlines()
    ends = [i for i, line in enumerate(lines) if line.startswith("CLOUD_CHECKED_PARTS56_PASS ")]
    if len(ends) != 1:
        raise ValueError("missing/repeated embedded checked_parts56 replay")
    split = ends[0] + 1
    if any(line.startswith(("CLOUD_CHECKED_PARTS4", "[NATIVE CHECKED PARTS4")) for line in lines[:split]):
        raise ValueError("checked_parts4 audit precedes prior replay completion")
    prior = checked.audit_log("\n".join(lines[:split]), previous_ledger["exports"], previous_ledger["embedded_table21"])
    if prior != previous_ledger:
        raise ValueError("same-process checked_parts56 differs from accepted predecessor")
    after = lines[split:]
    for bad in ("Fatal error:", "Error in included file", "Exception:"):
        if bad in text:
            raise ValueError("runtime failure marker")
    final = [line for line in after if line.startswith("CLOUD_CHECKED_PARTS4_PASS ")]
    if len(final) != 1 or not after or after[-1] != final[0] or after.count(AUDIT_MARKER) != 1:
        raise ValueError("missing/repeated/nonfinal checked_parts4 pass marker")
    match = re.fullmatch(r"CLOUD_CHECKED_PARTS4_PASS exports=9 axioms=3 definitions=(\d+) rewrites=34 new_definitions=(\d+)", final[0])
    if not match or int(match[1]) - int(match[2]) != len(prior["terms"]["DEFINITION"]):
        raise ValueError("invalid measured checked_parts4 definition delta")
    exports = [line.removeprefix("[NATIVE CHECKED PARTS4 EXPORT] ").split() for line in after if line.startswith("[NATIVE CHECKED PARTS4 EXPORT] ")]
    if len(expected) != 9 or len({r["name"] for r in expected}) != 9 or exports != [[r["name"], r["conclusion_hex"]] for r in expected]:
        raise ValueError("checked_parts4 exact export names/order/statements differ")
    audit_index = after.index(AUDIT_MARKER)
    if any(line.startswith("[NATIVE CHECKED PARTS4 EXPORT] ") for line in after[audit_index:]) or any(line.startswith("CLOUD_CHECKED_PARTS4_") for line in after[:audit_index]):
        raise ValueError("checked_parts4 export/state audit phases out of order")
    closed = [line.split("\t")[1:] for line in after if line.startswith("CLOUD_CHECKED_PARTS4_CLOSED\t")]
    if closed != [[r["name"], "0", "0"] for r in expected]:
        raise ValueError("checked_parts4 export hypotheses/free variables missing or nonempty")
    counts = {"AXIOM": 3, "DEFINITION": int(match[1]), "REWRITE": 34}
    terms = {kind: [] for kind in counts}
    for line in after:
        if line.startswith("CLOUD_CHECKED_PARTS4_TERM\t"):
            _, kind, index, hypotheses, free, encoded = line.split("\t")
            if kind not in counts or int(index) != len(terms[kind]) or int(hypotheses) != 0 or int(free) < 0:
                raise ValueError("invalid checked_parts4 theorem ledger")
            terms[kind].append({"free_variables": int(free), "conclusion_encoding": hol_evidence.decode_hex(encoded)})
    if any(len(terms[k]) != n for k, n in counts.items()):
        raise ValueError("incomplete checked_parts4 state ledger")
    if (terms["AXIOM"] != prior["terms"]["AXIOM"] or terms["REWRITE"] != prior["terms"]["REWRITE"] or
            terms["DEFINITION"][int(match[2]):] != prior["terms"]["DEFINITION"]):
        raise ValueError("checked_parts4 changed ordered prior axioms/rewrites/definition tail")
    state = {marker: hol_evidence.registry_rows(after, marker, marker.endswith("_TYPE"))
             for marker in ("CLOUD_CHECKED_PARTS4_TYPE", "CLOUD_CHECKED_PARTS4_CONSTANT")}
    for kind in ("TYPE", "CONSTANT"):
        old_rows = {tuple(row[1:]) for row in prior["state"]["CLOUD_CHECKED_PARTS56_" + kind]}
        if not old_rows <= {tuple(row[1:]) for row in state["CLOUD_CHECKED_PARTS4_" + kind]}:
            raise ValueError("checked_parts4 changed prior type/constant registry")
    return {"exports": expected, "state": state, "terms": terms,
            "new_definitions_observed": int(match[2]), "embedded_checked_parts56": prior}


def checked_parts4_recipe(prefix, core, foundation, checker_build, base32_build, base64_build,
                          relational11, table21, prior, build, core_result, prior_contract, units, scopes):
    stdlib = Path(core_result["stdlib"])
    dirs = {key: Path(value) for key, value in core_result["package_dirs"].items()}
    ocamlc = prefix / "bin/ocamlc"
    include = ["-I", str(stdlib), "-I", str(stdlib / "unix"), "-I", str(dirs["zarith"])]
    for path in (core, foundation, checker_build, base32_build, base64_build, relational11, table21, prior, build):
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

    compile("Checked_parts4_prestate", [], False)
    for unit in units:
        compile(unit, scopes[unit])
    compile("Native_checked_parts4_export_audit", [])
    compile("Checked_parts4_ledger", [])
    catalog, rel_units, table_units, table_scopes, previous_units, _, _, _, previous_scopes = prior_contract
    old_link = next(row["command"] for row in checked.checked_parts56_recipe(prefix, core, foundation,
        checker_build, base32_build, base64_build, relational11, table21, prior, core_result,
        catalog, rel_units, table_units, table_scopes, previous_units, previous_scopes) if row["label"] == "link")
    objects = old_link[old_link.index("zarith.cma") + 1:-2]
    if not objects or not all(path.endswith(".cmo") and Path(path).is_absolute() for path in objects):
        raise ValueError("unexpected prior object-link recipe")
    objects += [str(build / "checked_parts4_prestate.cmo")]
    objects += [str(build / (unit.lower() + ".cmo")) for unit in units]
    objects += [str(build / "native_checked_parts4_export_audit.cmo"), str(build / "checked_parts4_ledger.cmo")]
    add("link", [ocamlc, *include, "unix.cma", "zarith.cma", *objects, "-o", "checked_parts4.byte"], [build / "checked_parts4.byte"])
    add("objinfo", [prefix / "bin/ocamlobjinfo", build / "checked_parts4.byte"], [], 30)
    add("checked_parts4_replay", [prefix / "bin/ocamlrun", build / "checked_parts4.byte"], [], RUNTIME_SECONDS)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("prefix", "core-build", "foundation-build", "checker5-build", "base32-build", "base64-build",
                 "relational11-build", "table21-build", "checked-parts56-build", "build-dir", "evidence"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--execute", action="store_true", required=True)
    args = parser.parse_args()
    # This must precede path resolution, directory creation or any proof action.
    require_actual_predecessor_contract()
    cloud = Path(__file__).parent
    prefix = args.prefix.resolve(strict=True)
    core = args.core_build.resolve(strict=True)
    foundation = args.foundation_build.resolve(strict=True)
    checker = args.checker5_build.resolve(strict=True)
    base32 = args.base32_build.resolve(strict=True)
    base64 = args.base64_build.resolve(strict=True)
    relational11 = args.relational11_build.resolve(strict=True)
    table21 = args.table21_build.resolve(strict=True)
    prior = args.checked_parts56_build.resolve(strict=True)
    build = args.build_dir.resolve()
    if build.exists():
        raise FileExistsError("fresh checked_parts4 build required")
    previous, previous_ledger, _ = verify_predecessor(core, prefix, foundation, checker, base32,
                                                     base64, relational11, table21, prior)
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
    for path in [Path(__file__), Path(checked_review.__file__), prior / "checked_parts56-result.json",
                 prior / "checked_parts56-ledger.json", predecessor_review_path(), *provenance, *sources.values(), *[build / name for name in sources]]:
        inputs[str(path.resolve())] = linux_job.sha(path)
    result = {"status": "not_passed", "full_port_complete": False, "port_proof_acceptance": False,
              "historical_registry_identity_claimed": False, "baseline_project_units_replayed_if_passed": 210,
              "historical_mathematical_compile_argv_recovered": False,
              "historical_ordered_compiler_opens_recovered": True,
              "fresh_mathematical_compiler_opens": scopes,
              "core_build": str(core), "foundation_build": str(foundation), "checker5_build": str(checker),
              "base32_build": str(base32), "base64_build": str(base64), "relational11_build": str(relational11),
              "table21_build": str(table21), "checked_parts56_build": str(prior), "prefix": str(prefix),
              "checked_parts56_result_sha256": CHECKED_PARTS56_RESULT_SHA,
              "checked_parts56_ledger_sha256": CHECKED_PARTS56_LEDGER_SHA,
              "checked_parts56_actual_review_sha256": PREDECESSOR_ACTUAL_REVIEW_SHA,
              "checked_parts56_runtime_receipt_sha256": PREDECESSOR_RUNTIME_RECEIPT_SHA,
              "expected_export_ledger_sha256": LEDGER_SHA, "inputs": inputs, "commands": [],
              "scope": "4 selected checked-parts mathematical units after exact prefix206; not registry446 or stage2"}
    linux_job.exclusive_json(build / "inputs.json", result)
    try:
        attempts = {}
        for row in checked_parts4_recipe(prefix, core, foundation, checker, base32, base64, relational11,
                                         table21, prior, build, core_result, prior_contract, units, scopes):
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
        attempt = attempts["checked_parts4_replay"]
        ledger = audit_log((attempt / "command.log").read_text(), expected, previous_ledger)
        linux_job.exclusive_json(build / "checked_parts4-ledger.json", ledger)
        result.update(status="fresh_checked_parts4_exact9_exports_and_state_extension_passed", replay_attempt=str(attempt),
                      objinfo_attempt=str(attempts["objinfo"]), ledger_sha256=linux_job.sha(build / "checked_parts4-ledger.json"))
    except BaseException:
        result["exception"] = traceback.format_exc()
        raise
    finally:
        linux_job.exclusive_json(build / "checked_parts4-result.json", result)


if __name__ == "__main__":
    main()

