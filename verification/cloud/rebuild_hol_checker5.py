#!/usr/bin/env python3
"""Fresh checker5 install/con_leche replay after an audited Linux foundation.

Checks the forty exact historical exports and measured kernel-state extension.
Does not claim the historical446 registry, stage2 or full-port completion.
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
import rebuild_hol_foundation as foundation
import review_hol_foundation as foundation_review

LEDGER_SHA = "b0f133b7196b25cc4c6184cda357afd69ee104c91bbe9674d025e23f5cbf33fd"
OLD_AUDITOR_SHA = "3797317e22fb55f7e6d93c1238c8bed944a088697c5bd5c457f935be9ff4cbe6"
PRESTATE_SHA = "d80a901ea5628406a3d49a89ab6808284b35c878ab14c6cf7091cc3d67a93f4f"
AUDITOR_SHA = "f79c5550b41bb932e2880e9b9cf9761b391a3bd461d1313568563adecb82c110"
UNITS = ["Nat_install", "Zero_install", "Eq_install", "Quot_install", "Con_leche"]


def audit_log(text, expected, expected_foundation):
    lines = text.splitlines()
    foundation_ends = [i for i, line in enumerate(lines) if line.startswith("CLOUD_FOUNDATION_PASS ")]
    if len(foundation_ends) != 1:
        raise ValueError("missing or repeated embedded foundation replay")
    split = foundation_ends[0] + 1
    if any(line.startswith(("CLOUD_CHECKER5", "[CLOUD CHECKER5")) for line in lines[:split]):
        raise ValueError("checker5 audit output precedes foundation completion")
    prior = foundation.audit_log("\n".join(lines[:split]), expected_foundation)
    after = lines[split:]
    for bad in ("Fatal error:", "Error in included file", "Exception:"):
        if bad in text:
            raise ValueError("runtime failure marker")
    markers = [line for line in after if line.startswith("CLOUD_CHECKER5_PASS ")]
    if len(markers) != 1 or not after or after[-1] != markers[0]:
        raise ValueError("missing, repeated or nonfinal checker5 pass marker")
    match = re.fullmatch(r"CLOUD_CHECKER5_PASS exports=40 axioms=3 definitions=(\d+) rewrites=34 new_definitions=(\d+)", markers[0])
    if not match or int(match[1]) - int(match[2]) != len(prior["terms"]["DEFINITION"]):
        raise ValueError("invalid measured checker5 definition delta")
    exports = [line.removeprefix("[CLOUD CHECKER5 EXPORT] ").split() for line in after if line.startswith("[CLOUD CHECKER5 EXPORT] ")]
    wanted = [[r["name"], r["conclusion_hex"]] for r in expected]
    if len(expected) != 40 or len({r["name"] for r in expected}) != 40 or exports != wanted:
        raise ValueError("checker5 exact export statement/name/order mismatch")
    closed = [line.split("\t")[1:] for line in after if line.startswith("CLOUD_CHECKER5_CLOSED\t")]
    if closed != [[r["name"], "0", "0"] for r in expected]:
        raise ValueError("checker5 export hypotheses/free variables missing or nonempty")
    counts = {"AXIOM": 3, "DEFINITION": int(match[1]), "REWRITE": 34}
    terms = {kind: [] for kind in counts}
    for line in after:
        if line.startswith("CLOUD_CHECKER5_TERM\t"):
            _, kind, index, hypotheses, free, encoded = line.split("\t")
            if kind not in counts or int(index) != len(terms[kind]) or int(hypotheses) != 0 or int(free) < 0:
                raise ValueError("invalid checker5 theorem ledger")
            terms[kind].append({"free_variables": int(free), "conclusion_encoding": hol_evidence.decode_hex(encoded)})
    if any(len(terms[k]) != n for k, n in counts.items()):
        raise ValueError("incomplete checker5 kernel-state ledger")
    if (terms["AXIOM"] != prior["terms"]["AXIOM"] or terms["REWRITE"] != prior["terms"]["REWRITE"] or
            terms["DEFINITION"][int(match[2]):] != prior["terms"]["DEFINITION"]):
        raise ValueError("checker5 changed ordered prior axioms/rewrites/definition tail")
    state = {marker: hol_evidence.registry_rows(after, marker, marker.endswith("_TYPE"))
             for marker in ("CLOUD_CHECKER5_TYPE", "CLOUD_CHECKER5_CONSTANT")}
    for kind in ("TYPE", "CONSTANT"):
        old_rows = {tuple(row[1:]) for row in prior["state"]["CLOUD_FOUNDATION_" + kind]}
        new_rows = {tuple(row[1:]) for row in state["CLOUD_CHECKER5_" + kind]}
        if not old_rows <= new_rows:
            raise ValueError("checker5 changed prior type/constant registry")
    return {"exports": expected, "state": state, "terms": terms,
            "new_definitions_observed": int(match[2]), "embedded_foundation": prior}


def checker5_recipe(prefix, core, prior, build, core_result, foundation_units):
    stdlib = Path(core_result["stdlib"])
    dirs = {k: Path(v) for k, v in core_result["package_dirs"].items()}
    ocamlc = prefix / "bin/ocamlc"
    include = ["-I", str(stdlib), "-I", str(stdlib / "unix"), "-I", str(dirs["zarith"]),
               "-I", str(core), "-I", str(prior), "-I", str(build)]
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
    compile("Checker5_prestate", [], False)
    opens = ["Hol_loader", "Hol_fast", *foundation_units]
    for unit in UNITS[:-1]:
        compile(unit, opens)
        opens.append(unit)
    compile("Con_leche", ["Hol_loader", "Hol_fast"])
    compile("Checker5_ledger", [])
    objects = [core / (n + ".cmo") for n in ("bignum", "hol_loader", "hol_fast", "native_core_audit")]
    objects += [prior / "foundation_prestate.cmo"]
    objects += [prior / (u.lower() + ".cmo") for u in foundation_units]
    objects += [prior / "native_foundation_export_audit.cmo", prior / "foundation_ledger.cmo", build / "checker5_prestate.cmo"]
    objects += [build / (u.lower() + ".cmo") for u in UNITS]
    objects += [build / "checker5_ledger.cmo"]
    add("link", [ocamlc, *include, "unix.cma", "zarith.cma", *objects, "-o", "checker5.byte"], [build / "checker5.byte"])
    add("objinfo", [prefix / "bin/ocamlobjinfo", build / "checker5.byte"], [], 30)
    add("checker5_replay", [prefix / "bin/ocamlrun", build / "checker5.byte"], [], 180)
    return rows


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for name in ("prefix", "core-build", "foundation-build", "build-dir", "evidence"):
        ap.add_argument("--" + name, type=Path, required=True)
    ap.add_argument("--execute", action="store_true", required=True)
    args = ap.parse_args()
    repo = Path(__file__).resolve().parents[2]
    cloud = Path(__file__).parent
    logs = repo / "verification/logs"
    prefix = args.prefix.resolve(strict=True)
    core = args.core_build.resolve(strict=True)
    prior = args.foundation_build.resolve(strict=True)
    build = args.build_dir.resolve()
    if build.exists():
        raise FileExistsError("fresh checker5 build required")
    previous, previous_ledger, _ = foundation_review.verify_foundation_result(core, prefix, prior)
    core_result = json.loads((core / "bootstrap-result.json").read_text())
    catalog_path = logs / "hol-native-base774-feasibility-v1.json"
    catalog = json.loads(catalog_path.read_text())
    if linux_job.sha(catalog_path) != foundation.CATALOG_SHA or catalog["load_order"][17:22] != UNITS:
        raise ValueError("wrong immutable checker5 source/order catalog")
    foundation_units = catalog["load_order"][:17]
    rows = {r["unit"]: r for r in catalog["rows"]}
    ledger_path = logs / "hol-native-checker5-export-ledger-v1.json"
    old_auditor = logs / "hol-native-checker5-export-audit-v1.ml"
    for path, expected_hash in ((ledger_path, LEDGER_SHA), (old_auditor, OLD_AUDITOR_SHA),
                                (cloud / "checker5_prestate.ml", PRESTATE_SHA), (cloud / "checker5_ledger.ml", AUDITOR_SHA)):
        if linux_job.sha(path) != expected_hash:
            raise ValueError("changed checker5 source/audit contract: " + str(path))
    old_bindings = old_auditor.read_bytes().split(b"\n", 1)[1].split(b"let () =\n")[0]
    if not (cloud / "checker5_ledger.ml").read_bytes().split(b"\n", 1)[1].startswith(old_bindings):
        raise ValueError("historical forty export bindings not preserved exactly")
    expected = json.loads(ledger_path.read_text())
    sources = {}
    for unit in UNITS:
        path = repo / "hol-light" / (unit.lower() + ".ml")
        if linux_job.sha(path) != rows[unit]["artifacts"]["ml"]["sha256"]:
            raise ValueError("wrong exact checker5 source: " + unit)
        sources[path.name] = path
    for name in ("checker5_prestate.ml", "checker5_ledger.ml"):
        sources[name] = cloud / name
    os.environ.update(PATH=str(prefix / "bin") + os.pathsep + os.environ["PATH"], OCAMLLIB=str(prefix / "lib/ocaml"),
                      OCAMLPATH=str(prefix / "lib"), CAML_LD_LIBRARY_PATH=str(prefix / "lib/stublibs"), HOLLIGHT_DIR=str(core))
    for name in ("OCAMLPARAM", "OCAMLRUNPARAM", "OCAML_TOPLEVEL_PATH", "CAML_DEBUG_FILE"):
        os.environ.pop(name, None)
    build.mkdir(parents=True)
    for name, source in sources.items():
        (build / name).write_bytes(source.read_bytes())
    inputs = dict(previous["inputs"])
    for p in [Path(__file__), Path(foundation_review.__file__), prior / "foundation-result.json", prior / "foundation-ledger.json",
              ledger_path, old_auditor, *sources.values(), *[build / n for n in sources]]:
        inputs[str(p.resolve())] = linux_job.sha(p)
    result = {"status": "not_passed", "full_port_complete": False, "port_proof_acceptance": False,
              "historical_registry_identity_claimed": False, "baseline_project_units_replayed_if_passed": 22,
              "core_build": str(core), "foundation_build": str(prior), "prefix": str(prefix),
              "expected_export_ledger_sha256": LEDGER_SHA, "inputs": inputs, "commands": [],
              "scope": "Five mathematical install/con_leche units after exact foundation17; not registry446 or stage2"}
    linux_job.exclusive_json(build / "inputs.json", result)
    try:
        attempts = {}
        for row in checker5_recipe(prefix, core, prior, build, core_result, foundation_units):
            if any(linux_job.sha(p) != digest for p, digest in inputs.items()):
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
        attempt = attempts["checker5_replay"]
        ledger = audit_log((attempt / "command.log").read_text(), expected, previous_ledger["exports"])
        if ledger["embedded_foundation"] != previous_ledger:
            raise ValueError("embedded fresh foundation differs from previously accepted exact foundation ledger")
        linux_job.exclusive_json(build / "checker5-ledger.json", ledger)
        result.update(status="fresh_checker5_exact40_exports_and_state_extension_passed", replay_attempt=str(attempt),
                      objinfo_attempt=str(attempts["objinfo"]), ledger_sha256=linux_job.sha(build / "checker5-ledger.json"))
    except BaseException:
        result["exception"] = traceback.format_exc()
        raise
    finally:
        linux_job.exclusive_json(build / "checker5-result.json", result)


if __name__ == "__main__":
    main()
