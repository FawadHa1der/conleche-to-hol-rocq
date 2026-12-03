#!/usr/bin/env python3
"""Conditional exact base32 replay after a genuinely audited Linux checker5.

Freshly compiles the next32 original frontend units and audits440 exact exports.
The required checker5 receipt must actually exist and validate before any build.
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
import rebuild_hol_checker5 as checker
import review_hol_checker5 as checker_review

LEDGER_SHA = "9a22d86365c026feb3c38de5167c68148c8f3f2e8edc5959cdabf58cf858e8ae"
OLD_AUDITOR_SHA = "09f77810b3cb853641424b9871a166f3f3d54884d7f0e1a8fdd97c2b18896207"
PRESTATE_SHA = "d80a901ea5628406a3d49a89ab6808284b35c878ab14c6cf7091cc3d67a93f4f"
AUDITOR_SHA = "2072cbff6a45c8db49f29fc5ec2e937e459346c3f1d936c4569f7c7a594d6906"
AUDIT_MARKER = "[NATIVE BASE32 EXPORT AUDIT PASS] closed_exports=440 exactly_three_source_axioms=true"


def audit_log(text, expected, expected_checker, expected_foundation):
    lines = text.splitlines()
    ends = [i for i, line in enumerate(lines) if line.startswith("CLOUD_CHECKER5_PASS ")]
    if len(ends) != 1:
        raise ValueError("missing/repeated embedded checker5 replay")
    split = ends[0] + 1
    if any(line.startswith(("CLOUD_BASE32", "[NATIVE BASE32")) for line in lines[:split]):
        raise ValueError("base32 audit precedes prior replay completion")
    prior = checker.audit_log("\n".join(lines[:split]), expected_checker, expected_foundation)
    after = lines[split:]
    for bad in ("Fatal error:", "Error in included file", "Exception:"):
        if bad in text:
            raise ValueError("runtime failure marker")
    final = [line for line in after if line.startswith("CLOUD_BASE32_PASS ")]
    if len(final) != 1 or not after or after[-1] != final[0] or after.count(AUDIT_MARKER) != 1:
        raise ValueError("missing/repeated/nonfinal base32 pass marker")
    match = re.fullmatch(r"CLOUD_BASE32_PASS exports=440 axioms=3 definitions=(\d+) rewrites=34 new_definitions=(\d+)", final[0])
    if not match or int(match[1]) - int(match[2]) != len(prior["terms"]["DEFINITION"]):
        raise ValueError("invalid measured base32 definition delta")
    exports = [line.removeprefix("[NATIVE BASE32 EXPORT] ").split() for line in after if line.startswith("[NATIVE BASE32 EXPORT] ")]
    if len(expected) != 440 or len({r["name"] for r in expected}) != 440 or exports != [[r["name"], r["conclusion_hex"]] for r in expected]:
        raise ValueError("base32 exact export names/order/statements differ")
    audit_index = after.index(AUDIT_MARKER)
    if any(line.startswith("[NATIVE BASE32 EXPORT] ") for line in after[audit_index:]) or any(line.startswith("CLOUD_BASE32_") for line in after[:audit_index]):
        raise ValueError("base32 export/state audit phases out of order")
    closed = [line.split("\t")[1:] for line in after if line.startswith("CLOUD_BASE32_CLOSED\t")]
    if closed != [[r["name"], "0", "0"] for r in expected]:
        raise ValueError("base32 export hypotheses/free variables missing or nonempty")
    counts = {"AXIOM": 3, "DEFINITION": int(match[1]), "REWRITE": 34}
    terms = {kind: [] for kind in counts}
    for line in after:
        if line.startswith("CLOUD_BASE32_TERM\t"):
            _, kind, index, hypotheses, free, encoded = line.split("\t")
            if kind not in counts or int(index) != len(terms[kind]) or int(hypotheses) != 0 or int(free) < 0:
                raise ValueError("invalid base32 theorem ledger")
            terms[kind].append({"free_variables": int(free), "conclusion_encoding": hol_evidence.decode_hex(encoded)})
    if any(len(terms[k]) != n for k, n in counts.items()):
        raise ValueError("incomplete base32 state ledger")
    if (terms["AXIOM"] != prior["terms"]["AXIOM"] or terms["REWRITE"] != prior["terms"]["REWRITE"] or
            terms["DEFINITION"][int(match[2]):] != prior["terms"]["DEFINITION"]):
        raise ValueError("base32 changed ordered prior axioms/rewrites/definition tail")
    state = {marker: hol_evidence.registry_rows(after, marker, marker.endswith("_TYPE"))
             for marker in ("CLOUD_BASE32_TYPE", "CLOUD_BASE32_CONSTANT")}
    for kind in ("TYPE", "CONSTANT"):
        old_rows = {tuple(row[1:]) for row in prior["state"]["CLOUD_CHECKER5_" + kind]}
        if not old_rows <= {tuple(row[1:]) for row in state["CLOUD_BASE32_" + kind]}:
            raise ValueError("base32 changed prior type/constant registry")
    return {"exports": expected, "state": state, "terms": terms,
            "new_definitions_observed": int(match[2]), "embedded_checker5": prior}


def base32_recipe(prefix, core, foundation, prior, build, core_result, foundation_units, units):
    stdlib = Path(core_result["stdlib"])
    dirs = {k: Path(v) for k, v in core_result["package_dirs"].items()}
    ocamlc = prefix / "bin/ocamlc"
    include = ["-I", str(stdlib), "-I", str(stdlib / "unix"), "-I", str(dirs["zarith"]),
               "-I", str(core), "-I", str(foundation), "-I", str(prior), "-I", str(build)]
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
    compile("Base32_prestate", [], False)
    opens = ["Hol_loader", "Hol_fast", "Con_leche"]
    for unit in units:
        compile(unit, opens)
        opens.append(unit)
    compile("Native_base32_export_audit", [])
    compile("Base32_ledger", [])
    old_link = next(r["command"] for r in checker.checker5_recipe(prefix, core, foundation, prior, core_result, foundation_units) if r["label"] == "link")
    objects = old_link[old_link.index("zarith.cma") + 1:-2]
    if not objects or not all(p.endswith(".cmo") and Path(p).is_absolute() for p in objects):
        raise ValueError("unexpected prior object-link recipe")
    objects += [str(build / "base32_prestate.cmo")]
    objects += [str(build / (u.lower() + ".cmo")) for u in units]
    objects += [str(build / "native_base32_export_audit.cmo"), str(build / "base32_ledger.cmo")]
    add("link", [ocamlc, *include, "unix.cma", "zarith.cma", *objects, "-o", "base32.byte"], [build / "base32.byte"])
    add("objinfo", [prefix / "bin/ocamlobjinfo", build / "base32.byte"], [], 30)
    add("base32_replay", [prefix / "bin/ocamlrun", build / "base32.byte"], [], 180)
    return rows


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for name in ("prefix", "core-build", "foundation-build", "checker5-build", "build-dir", "evidence"):
        ap.add_argument("--" + name, type=Path, required=True)
    ap.add_argument("--execute", action="store_true", required=True)
    args = ap.parse_args()
    cloud = Path(__file__).parent
    repo = cloud.parent.parent
    logs = repo / "verification/logs"
    prefix = args.prefix.resolve(strict=True)
    core = args.core_build.resolve(strict=True)
    foundation = args.foundation_build.resolve(strict=True)
    prior = args.checker5_build.resolve(strict=True)
    build = args.build_dir.resolve()
    if build.exists():
        raise FileExistsError("fresh base32 build required")
    previous, previous_ledger, _ = checker_review.verify_checker5_result(core, prefix, foundation, prior)
    core_result = json.loads((core / "bootstrap-result.json").read_text())
    catalog_path = logs / "hol-native-base774-feasibility-v1.json"
    if linux_job.sha(catalog_path) != checker.foundation.CATALOG_SHA:
        raise ValueError("wrong immutable source catalog")
    catalog = json.loads(catalog_path.read_text())
    units = catalog["load_order"][22:54]
    if len(units) != 32 or len(set(units)) != 32:
        raise ValueError("wrong original base32 source order")
    rows = {r["unit"]: r for r in catalog["rows"]}
    ledger_path = logs / "hol-native-base32-export-ledger-v1.json"
    auditor = logs / "hol-native-base32-export-audit-v1.ml"
    for path, expected_hash in ((ledger_path, LEDGER_SHA), (auditor, OLD_AUDITOR_SHA),
                                (cloud / "base32_prestate.ml", PRESTATE_SHA), (cloud / "base32_ledger.ml", AUDITOR_SHA)):
        if linux_job.sha(path) != expected_hash:
            raise ValueError("changed base32 source/audit contract: " + str(path))
    expected = json.loads(ledger_path.read_text())
    if {r["name"].split(".", 1)[0] for r in expected} != set(units):
        raise ValueError("base32 exact export/source scope differs")
    sources = {}
    for unit in units:
        path = repo / "hol-light" / (unit.lower() + ".ml")
        if linux_job.sha(path) != rows[unit]["artifacts"]["ml"]["sha256"]:
            raise ValueError("wrong exact base32 mathematical source: " + unit)
        sources[path.name] = path
    sources["native_base32_export_audit.ml"] = auditor
    for name in ("base32_prestate.ml", "base32_ledger.ml"):
        sources[name] = cloud / name
    os.environ.update(PATH=str(prefix / "bin") + os.pathsep + os.environ["PATH"], OCAMLLIB=str(prefix / "lib/ocaml"),
                      OCAMLPATH=str(prefix / "lib"), CAML_LD_LIBRARY_PATH=str(prefix / "lib/stublibs"), HOLLIGHT_DIR=str(core))
    for name in ("OCAMLPARAM", "OCAMLRUNPARAM", "OCAML_TOPLEVEL_PATH", "CAML_DEBUG_FILE"):
        os.environ.pop(name, None)
    build.mkdir(parents=True)
    for name, source in sources.items():
        (build / name).write_bytes(source.read_bytes())
    inputs = dict(previous["inputs"])
    for path in [Path(__file__), Path(checker_review.__file__), prior / "checker5-result.json", prior / "checker5-ledger.json",
                 ledger_path, auditor, *sources.values(), *[build / n for n in sources]]:
        inputs[str(path.resolve())] = linux_job.sha(path)
    result = {"status": "not_passed", "full_port_complete": False, "port_proof_acceptance": False,
              "historical_registry_identity_claimed": False, "baseline_project_units_replayed_if_passed": 54,
              "core_build": str(core), "foundation_build": str(foundation), "checker5_build": str(prior), "prefix": str(prefix),
              "expected_export_ledger_sha256": LEDGER_SHA, "inputs": inputs, "commands": [],
              "scope": "32 mathematical frontend units after exact foundation17+checker5; not registry446 or stage2"}
    linux_job.exclusive_json(build / "inputs.json", result)
    try:
        attempts = {}
        for row in base32_recipe(prefix, core, foundation, prior, build, core_result, catalog["load_order"][:17], units):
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
        attempt = attempts["base32_replay"]
        ledger = audit_log((attempt / "command.log").read_text(), expected, previous_ledger["exports"], previous_ledger["embedded_foundation"]["exports"])
        if ledger["embedded_checker5"] != previous_ledger:
            raise ValueError("same-process prior checker5 ledger differs from actual accepted predecessor")
        linux_job.exclusive_json(build / "base32-ledger.json", ledger)
        result.update(status="fresh_base32_exact440_exports_and_state_extension_passed", replay_attempt=str(attempt),
                      objinfo_attempt=str(attempts["objinfo"]), ledger_sha256=linux_job.sha(build / "base32-ledger.json"))
    except BaseException:
        result["exception"] = traceback.format_exc()
        raise
    finally:
        linux_job.exclusive_json(build / "base32-result.json", result)


if __name__ == "__main__":
    main()
