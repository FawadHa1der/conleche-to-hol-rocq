#!/usr/bin/env python3
"""Fresh pinned Linux HOL bootstrap, separate from any port-proof acceptance.

Requires the reviewed shared linux_job runner and an already installed exact
toolchain. Keeps historical files intact and writes a new build generation.
"""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import tarfile
import traceback

import linux_job
import hol_evidence
import recover_hol_sources
from recover_hol_sources import ARCHIVE_ROOT, ARCHIVE_SHA256, PROVENANCE_SHA256

GIB = 1024 ** 3
CORE_AUDIT_SHA = "5a13653d01720f42f4449adc2dbdc2b0b984300f3405ec976d1fb435265a0373"
PASS = "CLOUD_HOL_BOOTSTRAP_PASS axioms=3 definitions=112 rewrites=34 closed_reflexivity=true"
CORE_MARKER = "[NATIVE HOL CORE AUDIT PASS] exactly_three_source_axioms=true closed_definitions=112 closed_rewrites=34 closed_reflexivity_rewrite=true"


def checked_output(argv):
    return subprocess.check_output([str(x) for x in argv], text=True, timeout=15).strip()


def streams_metadata_paths(prefix):
    return [prefix / ".opam-switch/switch-state",
            prefix / ".opam-switch/packages/camlp-streams.5.0.1/opam",
            prefix / ".opam-switch/install/camlp-streams.install",
            prefix / ".opam-switch/install/camlp-streams.changes"]


def verify_streams_install(prefix, package_dir, findlib_version):
    """Use the selected switch's installed state when META omits its version."""
    prefix = prefix.resolve(strict=True)
    package_dir = package_dir.resolve(strict=True)
    if (prefix not in package_dir.parents or
            package_dir != (prefix / "lib/camlp-streams").resolve(strict=True)):
        raise ValueError("camlp-streams package is not the selected switch installation")
    if findlib_version not in ("5.0.1", "[unspecified]"):
        raise ValueError("unexpected camlp-streams findlib version: " + findlib_version)
    metadata = streams_metadata_paths(prefix)
    if any(prefix not in p.resolve(strict=True).parents for p in metadata):
        raise ValueError("camlp-streams opam metadata escaped selected prefix")
    state = metadata[0].read_text()
    if len(re.findall(r"^[ \t]*installed[ \t]*:", state, re.M)) != 1:
        raise ValueError("missing or duplicate installed opam package field")
    sections = re.findall(r"^[ \t]*installed[ \t]*:\s*\[([^\]]*)\]", state, re.M)
    if len(sections) != 1 or not re.fullmatch(r'(?:\s*"[A-Za-z0-9_+.-]+"\s*)*', sections[0]):
        raise ValueError("malformed or ambiguous installed opam package list")
    packages = re.findall(r'"([A-Za-z0-9_+.-]+)"', sections[0])
    if [p for p in packages if p.startswith("camlp-streams.")] != ["camlp-streams.5.0.1"]:
        raise ValueError("exact installed camlp-streams.5.0.1 required")
    artifacts = sorted(p.resolve(strict=True) for p in package_dir.rglob("*") if p.is_file())
    if any(prefix not in p.parents for p in artifacts):
        raise ValueError("camlp-streams artifact escaped selected prefix")
    required = {"META", "camlp_streams.cma", "genlex.cmi", "stream.cmi", "opam"}
    if not required <= {p.name for p in artifacts}:
        raise ValueError("incomplete camlp-streams installation")
    return {"findlib_reported_version": findlib_version, "installed_opam_package": "camlp-streams.5.0.1",
            "version_authority": "selected prefix .opam-switch/switch-state installed package list",
            "package_directory": str(package_dir),
            "metadata_sha256": {str(p.resolve()): linux_job.sha(p) for p in metadata},
            "artifact_sha256": {str(p): linux_job.sha(p) for p in artifacts}}


def collect_input_paths(provenance, auditor, archive, build, source_names, prefix, stdlib, dirs):
    paths = [provenance, auditor, Path(__file__), Path(linux_job.__file__), Path(hol_evidence.__file__),
             Path(recover_hol_sources.__file__), archive, *streams_metadata_paths(prefix),
             *[build / name for name in source_names]]
    paths += [p for base in (prefix / "bin", stdlib, *dirs.values(), prefix / "lib/stublibs")
              for p in base.rglob("*") if p.is_file()]
    return sorted({p.resolve(strict=True) for p in paths})


def bootstrap_recipe(prefix, stdlib, dirs, build):
    ocamlc = prefix / "bin/ocamlc"
    include = ["-I", str(stdlib), "-I", str(stdlib / "unix"), "-I", str(dirs["zarith"]), "-I", str(build)]
    pp = [str(prefix / "bin/camlp5r"), "-I", str(dirs["camlp5"]), "pa_lexer.cmo", "pa_extend.cmo", "q_MLast.cmo"]
    rows = []
    def add(label, command, outputs, seconds=90):
        rows.append({"label": label, "command": [str(x) for x in command], "outputs": [str(x) for x in outputs], "seconds": seconds})
    add("pa_j", [ocamlc, "-w", "-a", "-safe-string", "-I", dirs["camlp5"], "-I", dirs["camlp-streams"],
                 "-pp", shlex.join(pp), "-c", "pa_j.ml"], [build / "pa_j.cmo", build / "pa_j.cmi"])
    for source, unit, preprocess in (("bignum_zarith.ml", "bignum", False), ("hol_loader.ml", "hol_loader", False),
                                     ("hol_fast_inlined.ml", "hol_fast", True), ("native_core_audit.ml", "native_core_audit", False),
                                     ("hol_core_ledger.ml", "hol_core_ledger", False)):
        command = [ocamlc, "-w", "-a", *include]
        if preprocess:
            command += ["-pp", shlex.join(pp + ["-I", str(build), "pa_j.cmo"])]
        add(unit, command + ["-c", source, "-o", unit + ".cmo"], [build / (unit + ".cmo"), build / (unit + ".cmi")])
    add("link", [ocamlc, *include, "unix.cma", "zarith.cma", "bignum.cmo", "hol_loader.cmo", "hol_fast.cmo",
                 "native_core_audit.cmo", "hol_core_ledger.cmo", "-o", "kernel.byte"], [build / "kernel.byte"])
    add("objinfo", [prefix / "bin/ocamlobjinfo", build / "kernel.byte"], [], 30)
    add("core_bootstrap", [prefix / "bin/ocamlrun", build / "kernel.byte"], [], 180)
    return rows


def validate_log(text):
    lines = text.splitlines()
    core = CORE_MARKER
    if lines.count(PASS) != 1 or lines.count(core) != 1 or lines[-1] != PASS or lines.index(core) >= lines.index(PASS):
        raise ValueError("missing, duplicate, or unordered audit marker")
    for bad in ("Fatal error:", "Error in included file", "Exception:", "CLOUD_HOL_HYP"):
        if bad in text:
            raise ValueError("rejected HOL log marker: " + bad)
    counts = {"AXIOM": 3, "DEFINITION": 112, "REWRITE": 34, "PROOF": 1}
    terms = {key: [] for key in counts}
    for line in lines:
        if line.startswith("CLOUD_HOL_TERM\t"):
            _, kind, idx, hyps, frees, encoded = line.split("\t")
            if kind not in counts or int(idx) != len(terms[kind]) or int(hyps) != 0:
                raise ValueError("invalid theorem ledger sequence or hypotheses")
            if not re.fullmatch(r"(?:[0-9a-f]{2})+", encoded):
                raise ValueError("invalid serialized term")
            if int(frees) < 0 or (kind == "PROOF" and int(frees) != 0):
                raise ValueError("open bootstrap witness")
            terms[kind].append({"free_variables": int(frees), "term_encoding": bytes.fromhex(encoded).decode()})
    if any(len(terms[key]) != count for key, count in counts.items()):
        raise ValueError("incomplete theorem ledger")
    registries = {}
    for marker in ("CLOUD_HOL_TYPE", "CLOUD_HOL_CONSTANT"):
        registries[marker] = hol_evidence.registry_rows(lines, marker, marker == "CLOUD_HOL_TYPE")
    return {"terms": terms, "registries": registries}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--prefix", type=Path, required=True)
    ap.add_argument("--core-sources", type=Path, required=True)
    ap.add_argument("--archive", type=Path, required=True)
    ap.add_argument("--build-dir", type=Path, required=True)
    ap.add_argument("--evidence", type=Path, required=True)
    ap.add_argument("--execute", action="store_true", required=True)
    args = ap.parse_args()
    repo = Path(__file__).resolve().parents[2]
    build = args.build_dir.resolve()
    if build.exists():
        raise FileExistsError("fresh build directory required")
    prefix = args.prefix.resolve(strict=True)
    provenance_file = repo / "verification/logs/hol-native-core-source-provenance-v1.json"
    if linux_job.sha(provenance_file) != PROVENANCE_SHA256:
        raise ValueError("historical core provenance hash mismatch")
    provenance = json.loads(provenance_file.read_text())
    if linux_job.sha(args.archive) != ARCHIVE_SHA256:
        raise ValueError("HOL archive hash mismatch")
    sources = {}
    for old, record in provenance["sources"].items():
        source = args.core_sources / Path(old).name
        if linux_job.sha(source) != record["sha256"]:
            raise ValueError("HOL core source hash mismatch: " + str(source))
        sources[source.name] = source.read_bytes()
    inline = args.core_sources / "hol_fast_inlined.ml"
    if linux_job.sha(inline) != provenance["inlined_source_sha256"]:
        raise ValueError("HOL inlined source hash mismatch")
    sources[inline.name] = inline.read_bytes()
    auditor = repo / "verification/logs/hol-native-new-core-audit-v1.ml"
    if linux_job.sha(auditor) != CORE_AUDIT_SHA:
        raise ValueError("historical auditor hash mismatch")
    sources["native_core_audit.ml"] = auditor.read_bytes()
    sources["hol_core_ledger.ml"] = (Path(__file__).parent / "hol_core_ledger.ml").read_bytes()
    with tarfile.open(args.archive) as archive:
        sources["pa_j.ml"] = archive.extractfile(ARCHIVE_ROOT + "/pa_j/pa_j_5.4_8.04.00.ml").read()
    # Preserve inherited network/CA credentials; only select this proof toolchain.
    os.environ["PATH"] = str(prefix / "bin") + os.pathsep + os.environ["PATH"]
    os.environ["OCAMLLIB"] = str(prefix / "lib/ocaml")
    os.environ["OCAMLPATH"] = str(prefix / "lib")
    os.environ["CAML_LD_LIBRARY_PATH"] = str(prefix / "lib/stublibs")
    os.environ["HOLLIGHT_DIR"] = str(build)
    for name in ("OCAMLPARAM", "OCAMLRUNPARAM", "OCAML_TOPLEVEL_PATH", "CAML_DEBUG_FILE"):
        os.environ.pop(name, None)
    ocamlc = prefix / "bin/ocamlc"
    ocamlrun = prefix / "bin/ocamlrun"
    camlp5 = prefix / "bin/camlp5r"
    findlib = prefix / "bin/ocamlfind"
    if checked_output([ocamlc, "-version"]) != "5.4.1":
        raise ValueError("exact OCaml 5.4.1 required")
    versions = {name: checked_output([findlib, "query", "-format", "%v", name]) for name in ("camlp5", "zarith", "camlp-streams")}
    if versions["camlp5"] != "8.05.03" or versions["zarith"] != "1.14":
        raise ValueError("exact HOL dependency versions required: " + repr(versions))
    dirs = {name: Path(checked_output([findlib, "query", name])).resolve(strict=True) for name in versions}
    stdlib = Path(checked_output([ocamlc, "-where"])).resolve(strict=True)
    if any(prefix not in path.parents for path in [stdlib, *dirs.values()]):
        raise ValueError("HOL dependency directory outside selected toolchain")
    streams_install = verify_streams_install(prefix, dirs["camlp-streams"], versions["camlp-streams"])
    build.mkdir(parents=True)
    for name, content in sources.items():
        (build / name).write_bytes(content)
    pins = collect_input_paths(provenance_file, auditor, args.archive, build, sources, prefix, stdlib, dirs)
    inputs = {str(p): linux_job.sha(p) for p in pins}
    manifest = {"status": "prepared", "created_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
                "source_sha256": {name: hashlib.sha256(data).hexdigest() for name, data in sources.items()},
                "inputs": inputs, "versions": versions, "commands": [], "full_port_complete": False,
                "camlp_streams_installation": streams_install,
                "port_proof_acceptance": False, "historical_artifacts_reused": False,
                "prefix": str(prefix), "stdlib": str(stdlib), "package_dirs": {k: str(v) for k,v in dirs.items()},
                "archive": str(args.archive.resolve()), "provenance_sha256": PROVENANCE_SHA256}
    linux_job.exclusive_json(build / "inputs.json", manifest)

    def run(label, command, outputs, seconds=90):
        if any(linux_job.sha(path) != h for path, h in inputs.items()):
            raise ValueError("pinned input changed before " + label)
        attempt, result = linux_job.run([str(x) for x in command], build, args.evidence,
                                       pins, outputs, seconds, GIB, 7 * GIB)
        manifest["commands"].append(hol_evidence.command_record(label, attempt, result))
        if result["status"] != "command_passed_not_proof_accepted":
            raise RuntimeError(label + " failed; see " + str(attempt))
        for output in outputs:
            pins.append(output)
            inputs[str(output)] = linux_job.sha(output)
        return attempt

    try:
        attempts = {}
        for row in bootstrap_recipe(prefix, stdlib, dirs, build):
            attempts[row["label"]] = run(row["label"], row["command"], [Path(p) for p in row["outputs"]], row["seconds"])
        info = attempts["objinfo"]
        attempt = attempts["core_bootstrap"]
        ledger = validate_log((attempt / "command.log").read_text())
        linux_job.exclusive_json(build / "core-ledger.json", ledger)
        manifest.update(status="fresh_HOL_core_bootstrap_and_axiom_audit_passed", bootstrap_attempt=str(attempt),
                        objinfo_attempt=str(info), core_ledger_sha256=linux_job.sha(build / "core-ledger.json"),
                        scope="Exact HOL core only; no project baseline, stage2, stage3 or full-port acceptance")
    except BaseException:
        manifest.update(status="not_passed", exception=traceback.format_exc())
        raise
    finally:
        linux_job.exclusive_json(build / "bootstrap-result.json", manifest)


if __name__ == "__main__":
    main()
