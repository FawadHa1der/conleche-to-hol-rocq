#!/usr/bin/env python3
"""Prepare a concrete launch candidate; prohibit subprocesses and proof locks."""
import datetime
import fcntl
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
C = ROOT / "verification/cloud"
PREFIX = Path("/workspace/.proof-native/opam/conleche-linux")
BUILD = Path("/workspace/.proof-native/linux-x64-decline-unified-v1")
ORIGIN = Path("/workspace/.proof-native/linux-x64artifact-v1/kernel-result-62e19f957c424385b493ea376d8fb34a.json")
sys.path.insert(0, str(C))

def blocked(*args, **kwargs):
    raise RuntimeError("Source/read-only preparation cannot launch tools or acquire a proof lock")

subprocess.Popen = blocked
fcntl.flock = blocked

def need(condition, why):
    if not condition:
        raise RuntimeError(why)

def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def read(path):
    def unique(items):
        out = {}
        for k, v in items:
            need(k not in out, "duplicate JSON key")
            out[k] = v
        return out
    return json.loads(Path(path).read_text(), object_pairs_hook=unique)

fixed = {
    "x64-decline-unified-source-plan-v1.json": "23f69c6e8e4f9ab24c113f7dfcdd7eecf5439ad332053a3c673e634e271cf355",
    "x64-decline-unified-root-source-review-v1.json": "9ab294a91648b05eed9936852bb5224f0ce7c49df3cc1fbc74853002e56e0a32",
    "x64-decline-unified-independent-source-review-v1.json": "432802539e8ab448015ef47b873ffecde1d6947b2af4d52e68d6f0813cd8433f",
    "x64-decline-unified-linux-dependencies-v1.json": "0fa8a9c7371f5a7a1a97ab6b5cf2993729969bde3ebe47d5140b915c483f9f17",
    "x64-decline-unified-linux-source-pins-v1.json": "6480093cf95585aeb16fe2fda9722010a2f9d20a521391147429ce53e61d84f7",
    "rocq_extend.py": "d68c6f2a844f83e35fccb12ae2877a0035f6c9ec4de7c3344fe8f9a3676b5aaa",
    "rocq_fresh.py": "b640fdbc3a6027ef85de1561dd918f8cf225321e6c39f4fd38bc48d046ce826f",
    "rocq_dependencies.py": "e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c",
    "linux_job.py": "d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6",
}
inputs = {}
aliases = {}
def pin(path, expected=None):
    path = Path(path).absolute()
    actual = sha(path)
    need(expected is None or actual == expected, "input hash changed: " + str(path))
    inputs[str(path)] = actual
    aliases[str(path)] = str(path.resolve(strict=True))
    return actual

for name, expected in fixed.items():
    pin(C / name, expected)
need(not BUILD.exists() and not BUILD.is_symlink(), "destination must be completely absent")
import rocq_extend as e
import rocq_dependencies as dep
e.linux_job.run = blocked
e.copy_checked = blocked
e.main = blocked
e.fresh.main = blocked
source_plan = read(C / "x64-decline-unified-source-plan-v1.json")
plan = read(C / "x64-decline-unified-linux-dependencies-v1.json")
pins = read(C / "x64-decline-unified-linux-source-pins-v1.json")
need(plan == dep.plan(["X64DeclineUnified"]), "complete source map no longer reproduces")
need(plan["module_count"] == len(plan["order"]) == len(plan["modules"]) == 8, "eight-source closure")
need(pins == {name: row["sha256"] for name, row in plan["modules"].items()}, "incomplete source pins")
for name, row in plan["modules"].items():
    pin(ROOT / row["path"], row["sha256"])
need(sum(len(row["imports"]) for row in plan["modules"].values()) == 21, "import edges")
for path in PREFIX.rglob("*"):
    if path.is_file():
        aliases[str(path)] = str(path.resolve(strict=True))
pin(ORIGIN, "a27fb2d04db2dccdde0c60ffd0783d3e7e79a8a035ba05a81c292594f3fdc02f")
pin(ORIGIN.parent / "identity.json", "0a0fabf698e98a88fd091eb65f975ec2b0b26f6cb7a99ff4034ac724cf264ca8")
origin = e.verify_origin(ORIGIN, inputs[str(ORIGIN)], PREFIX, inputs[str(ORIGIN.parent / "identity.json")])
need(len(origin["modules"]) == 54, "full artifact54 origin required")
need(origin["identity"]["driver_sha256"] == fixed["rocq_fresh.py"], "only full fresh origin")
for path, value in {**origin["metadata"], **origin["artifacts"]}.items():
    pin(path, value)
    if path.endswith(".json"):
        read(path)
for relative, value in origin["identity"]["library_sha256"].items():
    pin(PREFIX / relative, value)
reused = sorted(e.select_reuse(origin["modules"], plan))
compiled = [name for name in plan["order"] if name not in reused]
need(reused == ["X64", "X64Abi", "X64Layout", "X64Parse", "X64Proofs", "X64Words"], "reuse set changed")
need(compiled == ["X64DeclineBytes", "X64DeclineUnified"], "new compile set changed")
print("Full artifact54 origin and the six exact reusable objects verified read-only.", flush=True)

argv = list(source_plan["proposed_command_argv_not_executed"])
need(argv[:2] == ["python3", "verification/cloud/rocq_extend.py"], "unexpected proposed executable")
argv[0] = str(Path(sys.executable).absolute())
python_sha = pin(argv[0])
numeric = {"compile_rss_gib", "compile_seconds", "audit_rss_gib", "audit_seconds", "reserve_gib"}
request = {}
for i in range(2, len(argv), 2):
    need(argv[i].startswith("--") and i + 1 < len(argv), "noncanonical command options")
    key = argv[i][2:].replace("-", "_")
    need(key not in request, "duplicate command option")
    request[key] = float(argv[i + 1]) if key in numeric else argv[i + 1]
request["source_root"] = []
need(set(request) == numeric | {"origin_kernel_result", "origin_kernel_result_sha256", "origin_identity_sha256", "plan", "source_pins", "prefix", "build", "source_root"}, "unexpected/missing option")
need((request["compile_rss_gib"], request["compile_seconds"], request["audit_rss_gib"], request["audit_seconds"], request["reserve_gib"]) == (2, 300, 2, 1800, 7), "resource policy changed")
need(request["build"] == str(BUILD) and request["prefix"] == str(PREFIX), "destination/prefix mismatch")
need(request["origin_kernel_result"] == str(ORIGIN), "no extension chaining")
need(request["origin_kernel_result_sha256"] == inputs[str(ORIGIN)], "origin result argument")
need(request["origin_identity_sha256"] == inputs[str(ORIGIN.parent / "identity.json")], "origin identity argument")
request_bytes = (json.dumps(request, indent=2, sort_keys=True) + "\n").encode()
for path, expected in inputs.items():
    need(sha(path) == expected, "input changed during preparation: " + path)
for path, resolved in aliases.items():
    need(str(Path(path).resolve(strict=True)) == resolved, "alias retargeted during preparation: " + path)
need(e.fresh.libraries(PREFIX) == origin["identity"]["library_sha256"], "complete selected tool inventory changed")
need(not BUILD.exists() and not BUILD.is_symlink(), "destination appeared during preparation")

candidate = {
    "schema": 1,
    "recorded_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "prepared_by": "/root/obligation_audit",
    "status": "concrete_unexecuted_candidate_for_root_review_and_serial_slot_authorization",
    "preparation_script_sha256": sha(__file__),
    "root_launch_authorized": False,
    "execution_attempted": False,
    "proof_tools_launched_by_preparer": False,
    "proof_lock_acquired_by_preparer": False,
    "proof_acceptance": False,
    "full_port_complete": False,
    "cwd": str(ROOT),
    "command_argv": argv,
    "python": {"invoked_path": argv[0], "resolved_path": aliases[argv[0]], "sha256": python_sha},
    "build_path_absent_at_preparation": str(BUILD),
    "outer_request_expected": request,
    "outer_request_expected_sha256": hashlib.sha256(request_bytes).hexdigest(),
    "outer_request_binding_required": "Frozen d68 does not bind outer request.json in identity/result. Root must hash/freeze this candidate before launch, verify actual request.json against this exact expected object/serialization, and preserve both with the completed or failed whole-build archive. Actual audit must independently check every child resource policy.",
    "reviewed_controls_sha256": fixed,
    "source_pins": pins,
    "module_count": 8,
    "import_edges": 21,
    "target": "X64DeclineUnified",
    "verified_origin_reuse": reused,
    "fresh_compile_in_order": compiled,
    "origin": {
        "format": "kernel-passed full b640 fresh-driver origin; not an extension result",
        "result": str(ORIGIN), "result_sha256": inputs[str(ORIGIN)],
        "identity_sha256": inputs[str(ORIGIN.parent / "identity.json")],
        "source_modules": 54, "complete_readonly_d68_verification_passed": True,
        "library_files_checked": len(origin["identity"]["library_sha256"]),
        "metadata_files_checked": len(origin["metadata"]), "artifacts_checked": len(origin["artifacts"]),
        "tool_sha256": origin["identity"]["tool_sha256"],
        "historical_policy_limit": "Original origin receipts are verified as inherited evidence; the new limits below do not retroactively apply to historical compilation."
    },
    "resource_policy": {
        "compile": {"rss_cap_bytes": 2147483648, "timeout_seconds": 300},
        "authoritative_coqdep_each": {"rss_cap_bytes": 1073741824, "timeout_seconds": 120},
        "whole_eight_module_kernel": {"rss_cap_bytes": 2147483648, "timeout_seconds": 1800},
        "linux_headroom_reserve_bytes": 7516192768, "sample_interval_seconds": 0.1,
        "serial_only": True, "fresh_runtime_admission_required": True
    },
    "prelaunch_requirements": [
        "Root independently reads and authorizes this concrete candidate and assigns the exclusive serial proof slot.",
        "Rehash controls, all eight sources, interpreter, full origin and selected toolchain; confirm their symlink targets and the absent fresh destination before launch.",
        "No COQPATH, ROCQPATH, OCAMLPARAM or OCAMLRUNPARAM override; driver selects the pinned prefix runtime directories. No added source roots, resume or extension-result origin.",
        "Runtime linux_job admission must meet RSS cap plus 7 GiB reserve; preflight observations never replace admission. Do not alter caps or sources during a run."
    ],
    "expected_evidence": [
        "Fresh authoritative coqdep sort and adjacency for all eight sources before any object reuse.",
        "Six exclusive hash-checked object copies from the verified artifact54 origin, each preserving exact source, dependency-object and original compilation receipt linkage.",
        "Two fresh compiler receipts for unchanged X64DeclineBytes and new X64DeclineUnified; existing byte-extension objects are not reused.",
        "Recursive coqchk of ConLeche.X64DeclineUnified over the complete eight-module source/object closure, all four forbidden assumption categories empty.",
        "Terminal failure or success receipts, all logs/samples/input/output hashes, unchanged sources/tools/aliases, and whole-build archive; independent actual result and bounded correspondence review before any proof acceptance."
    ],
    "bounded_scope": source_plan["exact_scope"],
    "remaining_limits": ["No hardware ISA or ELF loader/relocation/permissions/fault refinement.", "No accepting path, full checker/source/compiler correspondence, or full-port completion."],
    "preparation_checks": {"all_inputs_stable": True, "aliases_stable": len(aliases), "files_hashed": len(inputs), "proof_processes_disabled": True, "proof_lock_disabled": True},
}
out = C / "x64-decline-unified-launch-candidate-v1.json"
with out.open("x") as stream:
    json.dump(candidate, stream, indent=2, sort_keys=True)
    stream.write("\n")
print(json.dumps({"candidate": str(out), "sha256": sha(out), "expected_outer_request_sha256": candidate["outer_request_expected_sha256"], "root_launch_authorized": False, "execution_attempted": False}))
