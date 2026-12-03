#!/usr/bin/env python3
"""Rebuild/replay the exact historical 17-module, 416-export HOL foundation.

This fresh generation does not claim historical process registry identity,
accepted registry446, stage2, or full-port completion.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import tarfile
import traceback

import linux_job
import hol_evidence
from bootstrap_hol import checked_output, validate_log, bootstrap_recipe, collect_input_paths, CORE_MARKER, CORE_AUDIT_SHA, verify_streams_install
from recover_hol_sources import ARCHIVE_ROOT, ARCHIVE_SHA256, PROVENANCE_SHA256

LEDGER_SHA = "12c85905d1bc4758c409354df10acb7c301f688da595ad69b26d165bba2ea207"
PROPOSAL_SHA = "ee3bc5b0071ef7f25370b51e4d39b658990ee46eafdefb5039df4da85da0c5a0"
CATALOG_SHA = "dcc72fa0eab8fa7729fec89445d05416e90ccf4268fe0b417e062e205e1f243c"
EXPORT_MARKER = "[NATIVE FOUNDATION EXPORT AUDIT PASS] closed_exports=416 exactly_three_source_axioms=true"


def verify_core_recipe(result, core, prefix):
    stdlib = Path(result["stdlib"]).resolve()
    dirs = {k: Path(v).resolve() for k,v in result["package_dirs"].items()}
    if result["prefix"] != str(prefix) or set(dirs) != {"camlp5", "zarith", "camlp-streams"}:
        raise ValueError("core toolchain path binding mismatch")
    for path in [stdlib, *dirs.values()]:
        if prefix not in path.parents:
            raise ValueError("core dependency escaped toolchain prefix")
    recipe = bootstrap_recipe(prefix, stdlib, dirs, core)
    if len(result["commands"]) != len(recipe):
        raise ValueError("incomplete core command recipe")
    for entry, expected in zip(result["commands"], recipe):
        if entry["label"] != expected["label"] or entry["command"] != expected["command"] or entry["cwd"] != str(core) or set(entry["outputs"]) != set(expected["outputs"]):
            raise ValueError("core command does not implement pinned bootstrap recipe")


def verify_core_result(core, prefix=None):
    result = json.loads((core / "bootstrap-result.json").read_text())
    if result["status"] != "fresh_HOL_core_bootstrap_and_axiom_audit_passed":
        raise ValueError("audited fresh core required")
    labels = ["pa_j", "bignum", "hol_loader", "hol_fast", "native_core_audit", "hol_core_ledger", "link", "objinfo", "core_bootstrap"]
    if [row["label"] for row in result["commands"]] != labels:
        raise ValueError("incomplete or reordered core command chain")
    prefix = Path(result["prefix"]) if prefix is None else prefix
    verify_core_recipe(result, core, prefix)
    versions = result["versions"]
    if versions["camlp5"] != "8.05.03" or versions["zarith"] != "1.14":
        raise ValueError("core dependency versions differ from required toolchain")
    streams = verify_streams_install(prefix, Path(result["package_dirs"]["camlp-streams"]), versions["camlp-streams"])
    if result["camlp_streams_installation"] != streams:
        raise ValueError("core camlp-streams installation evidence mismatch")
    repo = Path(__file__).resolve().parents[2]
    provenance_path = repo / "verification/logs/hol-native-core-source-provenance-v1.json"
    if linux_job.sha(provenance_path) != PROVENANCE_SHA256 or result["provenance_sha256"] != PROVENANCE_SHA256:
        raise ValueError("historical provenance identity mismatch")
    provenance = json.loads(provenance_path.read_text())
    source_hashes = {Path(old).name: row["sha256"] for old,row in provenance["sources"].items()}
    source_hashes.update({"hol_fast_inlined.ml": provenance["inlined_source_sha256"], "native_core_audit.ml": CORE_AUDIT_SHA,
                         "hol_core_ledger.ml": linux_job.sha(Path(__file__).with_name("hol_core_ledger.ml"))})
    if linux_job.sha(result["archive"]) != ARCHIVE_SHA256:
        raise ValueError("HOL source archive changed")
    with tarfile.open(result["archive"]) as archive:
        source_hashes["pa_j.ml"] = hashlib.sha256(archive.extractfile(ARCHIVE_ROOT + "/pa_j/pa_j_5.4_8.04.00.ml").read()).hexdigest()
    if result["source_sha256"] != source_hashes:
        raise ValueError("core source manifest does not match pinned exact sources")
    for name,digest in source_hashes.items():
        if linux_job.sha(core / name) != digest or result["inputs"].get(str(core / name)) != digest:
            raise ValueError("built core source identity mismatch")
    actual_base = {str(p) for p in collect_input_paths(provenance_path,
        repo / "verification/logs/hol-native-new-core-audit-v1.ml", Path(result["archive"]),
        core, source_hashes, prefix, Path(result["stdlib"]), {k: Path(v) for k,v in result["package_dirs"].items()})}
    generated = {p for entry in result["commands"] for p in entry["outputs"]}
    if set(result["inputs"]) - generated != actual_base:
        raise ValueError("core base inventory missing or additional input")
    checked = {}
    receipts = []
    for entry in result["commands"]:
        receipts.append(hol_evidence.verify_command(entry, linux_job.sha(linux_job.__file__), checked))
    hol_evidence.verify_input_chain(receipts, result["inputs"])
    for path, digest in result["inputs"].items():
        if path not in checked:
            checked[path] = linux_job.sha(path)
        if checked[path] != digest:
            raise ValueError("fresh core input/output changed: " + path)
    run = result["commands"][-1]
    if run["command"][-1] != str(core / "kernel.byte") or run["attempt"] != result["bootstrap_attempt"]:
        raise ValueError("bootstrap run does not refer to linked kernel")
    linked = result["commands"][6]["outputs"]
    if linked.get(str(core / "kernel.byte")) != result["inputs"].get(str(core / "kernel.byte")):
        raise ValueError("core link/output lineage mismatch")
    ledger = validate_log((Path(run["attempt"]) / "command.log").read_text())
    ledger_path = core / "core-ledger.json"
    if linux_job.sha(ledger_path) != result["core_ledger_sha256"] or json.loads(ledger_path.read_text()) != ledger:
        raise ValueError("core term ledger mismatch")
    return result


def audit_log(text, expected):
    lines = text.splitlines()
    if any(x in text for x in ("Fatal error:", "Exception:", "Error in included file")):
        raise ValueError("HOL runtime error in foundation log")
    if lines.count(EXPORT_MARKER) != 1:
        raise ValueError("missing/duplicate foundation audit marker")
    exports = [i for i,line in enumerate(lines) if line.startswith("[NATIVE FOUNDATION EXPORT] ")]
    if lines.count(CORE_MARKER) != 1 or not exports or not (lines.index(CORE_MARKER) < exports[0] <= exports[-1] < lines.index(EXPORT_MARKER)):
        raise ValueError("core/export runtime audit phase ordering mismatch")
    final = [line for line in lines if line.startswith("CLOUD_FOUNDATION_PASS ")]
    if len(final) != 1 or lines[-1] != final[0]:
        raise ValueError("missing/duplicate/misordered final foundation marker")
    match = re.fullmatch(r"CLOUD_FOUNDATION_PASS exports=416 axioms=3 definitions=(\d+) rewrites=34 new_definitions=(\d+)", final[0])
    if not match or int(match[1]) - int(match[2]) != 112:
        raise ValueError("invalid dynamic foundation definition count")
    rows = [line.removeprefix("[NATIVE FOUNDATION EXPORT] ").split() for line in lines if line.startswith("[NATIVE FOUNDATION EXPORT] ")]
    wanted = [[row["name"], row["conclusion_hex"]] for row in expected]
    if rows != wanted or len({name for name, term in rows}) != 416:
        raise ValueError("foundation export names/order/exact structural conclusions differ")
    closed = [line.split("\t")[1:] for line in lines if line.startswith("CLOUD_FOUNDATION_CLOSED\t")]
    if closed != [[row["name"], "0", "0"] for row in expected]:
        raise ValueError("missing, open, or duplicate export hypothesis/free-variable audit")
    counts = {"AXIOM": 3, "DEFINITION": int(match[1]), "REWRITE": 34}
    terms = {key: [] for key in counts}
    for line in lines:
        if line.startswith("CLOUD_FOUNDATION_TERM\t"):
            _, kind, idx, hyps, frees, encoded = line.split("\t")
            if kind not in counts or int(idx) != len(terms[kind]) or int(hyps) != 0 or int(frees) < 0 or not re.fullmatch(r"(?:[0-9a-f]{2})+", encoded):
                raise ValueError("invalid foundation state ledger")
            terms[kind].append({"free_variables": int(frees), "conclusion_encoding": bytes.fromhex(encoded).decode()})
    if any(len(terms[key]) != count for key, count in counts.items()):
        raise ValueError("incomplete foundation state ledger")
    state = {}
    for marker in ("CLOUD_FOUNDATION_TYPE", "CLOUD_FOUNDATION_CONSTANT"):
        state[marker] = hol_evidence.registry_rows(lines, marker, marker == "CLOUD_FOUNDATION_TYPE")
    return {"exports": expected, "state": state, "terms": terms, "new_definitions_observed": int(match[2])}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for name in ("prefix", "core-build", "build-dir", "evidence"):
        ap.add_argument("--" + name, type=Path, required=True)
    ap.add_argument("--execute", action="store_true", required=True)
    args = ap.parse_args()
    repo = Path(__file__).resolve().parents[2]
    logs = repo / "verification/logs"
    build = args.build_dir.resolve()
    if build.exists():
        raise FileExistsError("fresh foundation build directory required")
    core = args.core_build.resolve(strict=True)
    core_result = verify_core_result(core, args.prefix.resolve(strict=True))
    inputs = dict(core_result["inputs"])
    for path, digest in inputs.items():
        if linux_job.sha(path) != digest:
            raise ValueError("fresh core input/output changed: " + path)
    ledger_path = logs / "hol-native-foundation17-export-ledger-v1.json"
    if linux_job.sha(ledger_path) != LEDGER_SHA:
        raise ValueError("historical foundation export ledger hash mismatch")
    expected = json.loads(ledger_path.read_text())
    proposal_path = logs / "hol-native-foundation17-start-proposal-v1.json"
    if linux_job.sha(proposal_path) != PROPOSAL_SHA:
        raise ValueError("historical foundation proposal hash mismatch")
    proposal = json.loads(proposal_path.read_text())
    catalog_path = logs / "hol-native-base774-feasibility-v1.json"
    if linux_job.sha(catalog_path) != CATALOG_SHA:
        raise ValueError("historical source catalog hash mismatch")
    catalog = {r["unit"]: r for r in json.loads(catalog_path.read_text())["rows"]}
    units = [Path(name).stem.capitalize() for name in proposal["initial_objects"][:-1]]
    sources = {}
    for unit in units:
        source = repo / "hol-light" / (unit.lower() + ".ml")
        if linux_job.sha(source) != catalog[unit]["artifacts"]["ml"]["sha256"]:
            raise ValueError("historical foundation source hash mismatch: " + unit)
        sources[unit.lower() + ".ml"] = source
    audit = logs / "hol-native-foundation-export-audit-v1.ml"
    expected_audit = next(h for p, h in proposal["pinned_files"].items() if p.endswith("hol-native-foundation-export-audit-v1.ml"))
    if linux_job.sha(audit) != expected_audit:
        raise ValueError("historical foundation auditor hash mismatch")
    sources["native_foundation_export_audit.ml"] = audit
    for name in ("foundation_prestate.ml", "foundation_ledger.ml"):
        sources[name] = Path(__file__).parent / name
    prefix = args.prefix.resolve(strict=True)
    os.environ["PATH"] = str(prefix / "bin") + os.pathsep + os.environ["PATH"]
    os.environ["OCAMLLIB"] = str(prefix / "lib/ocaml")
    os.environ["OCAMLPATH"] = str(prefix / "lib")
    os.environ["CAML_LD_LIBRARY_PATH"] = str(prefix / "lib/stublibs")
    os.environ["HOLLIGHT_DIR"] = str(core)
    for name in ("OCAMLPARAM", "OCAMLRUNPARAM", "OCAML_TOPLEVEL_PATH", "CAML_DEBUG_FILE"):
        os.environ.pop(name, None)
    ocamlc = prefix / "bin/ocamlc"
    if str(ocamlc.resolve()) not in inputs:
        raise ValueError("compiler must be pinned by accepted core bootstrap")
    stdlib = Path(checked_output([ocamlc, "-where"]))
    camlp5 = Path(checked_output([prefix / "bin/ocamlfind", "query", "camlp5"]))
    zarith = Path(checked_output([prefix / "bin/ocamlfind", "query", "zarith"]))
    build.mkdir(parents=True)
    for name, source in sources.items():
        (build / name).write_bytes(source.read_bytes())
    for p in [Path(__file__), Path(linux_job.__file__), Path(hol_evidence.__file__), ledger_path, proposal_path, catalog_path,
              core / "bootstrap-result.json", *sources.values(), *[build / n for n in sources]]:
        inputs[str(p.resolve())] = linux_job.sha(p)
    result = {"status": "not_passed", "scope": "Fresh17-module foundation only; not registry446 or stage2",
              "full_port_complete": False, "port_proof_acceptance": False, "historical_registry_identity_claimed": False,
              "expected_export_ledger_sha256": LEDGER_SHA, "commands": [], "inputs": inputs}
    linux_job.exclusive_json(build / "inputs.json", result)
    include = ["-I", str(stdlib), "-I", str(stdlib / "unix"), "-I", str(zarith), "-I", str(core), "-I", str(build)]
    pp = shlex.join([str(prefix / "bin/camlp5r"), "-I", str(camlp5), "pa_lexer.cmo", "pa_extend.cmo", "q_MLast.cmo", "-I", str(core), "pa_j.cmo"])

    def run(label, command, outputs, seconds=90):
        if any(linux_job.sha(p) != h for p, h in inputs.items()):
            raise ValueError("input changed before " + label)
        attempt, receipt = linux_job.run([str(x) for x in command], build, args.evidence,
                                        list(inputs), outputs, seconds, 1024 ** 3, 7 * 1024 ** 3)
        result["commands"].append(hol_evidence.command_record(label, attempt, receipt))
        if receipt["status"] != "command_passed_not_proof_accepted":
            raise RuntimeError(label + " failed: " + str(attempt))
        for output in outputs:
            inputs[str(output)] = linux_job.sha(output)
        return attempt

    def compile_unit(unit, opens, preprocess=True):
        name = unit.lower()
        command = [ocamlc, "-w", "-a", *include]
        for opened in opens:
            command += ["-open", opened]
        if preprocess:
            command += ["-pp", pp]
        command += ["-c", name + ".ml", "-o", name + ".cmo"]
        run("compile_" + unit, command, [build / (name + ".cmo"), build / (name + ".cmi")])

    try:
        compile_unit("Foundation_prestate", [], False)
        opens = ["Hol_loader", "Hol_fast"]
        for unit in units:
            compile_unit(unit, opens)
            opens.append(unit)
        compile_unit("Native_foundation_export_audit", [], False)
        compile_unit("Foundation_ledger", [], False)
        objects = [core / (n + ".cmo") for n in ("bignum", "hol_loader", "hol_fast", "native_core_audit")]
        objects += [build / "foundation_prestate.cmo"]
        objects += [build / (u.lower() + ".cmo") for u in units]
        objects += [build / "native_foundation_export_audit.cmo", build / "foundation_ledger.cmo"]
        run("link", [ocamlc, *include, "unix.cma", "zarith.cma", *objects, "-o", "foundation.byte"], [build / "foundation.byte"])
        info = run("objinfo", [prefix / "bin/ocamlobjinfo", build / "foundation.byte"], [], 30)
        attempt = run("foundation_replay", [prefix / "bin/ocamlrun", build / "foundation.byte"], [], 180)
        ledger = audit_log((attempt / "command.log").read_text(), expected)
        linux_job.exclusive_json(build / "foundation-ledger.json", ledger)
        result.update(status="fresh_foundation17_exact416_export_audit_passed", replay_attempt=str(attempt),
                      objinfo_attempt=str(info), ledger_sha256=linux_job.sha(build / "foundation-ledger.json"))
    except BaseException:
        result["exception"] = traceback.format_exc()
        raise
    finally:
        linux_job.exclusive_json(build / "foundation-result.json", result)


if __name__ == "__main__":
    main()
