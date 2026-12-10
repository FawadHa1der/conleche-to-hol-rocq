#!/usr/bin/env python3
"""Bounded source-only checks; never runs a proof compiler or modifies a source."""
from pathlib import Path
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
NAME = "AguaLArenaPoolCopy0Loop.v"
FAILED = Path("/workspace/.proof-native/linux-persistent-string-promotion-v4") / NAME


def sha(data):
    return hashlib.sha256(data).hexdigest()


before = (HERE / "before" / NAME).read_bytes()
after = (HERE / "after" / NAME).read_bytes()
record = json.loads((HERE / "diagnosis.json").read_text())
checks = {}


def check(name, condition):
    checks[name] = bool(condition)
    if not condition:
        raise AssertionError(name)


check("preserved_before_hash", sha(before) == record["original_sha256"])
check("candidate_hash", sha(after) == record["candidate_sha256"])
check("patch_hash", sha((HERE / "proof-only.patch").read_bytes()) == record["proof_only_patch_sha256"])
check("canonical_source_unchanged", (REPO / "rocq" / NAME).read_bytes() == before)
check("failed_build_source_unchanged", FAILED.read_bytes() == before)

start = b"Theorem copy0_body_success p k s signal t :\n"


def outside_body(data):
    theorem_at = data.index(start)
    proof_at = data.index(b"Proof.\n", theorem_at) + len(b"Proof.\n")
    proof_end = data.index(b"Qed.\n", proof_at)
    return data[:proof_at], data[proof_at:proof_end], data[proof_end:]


old_prefix, old_proof, old_suffix = outside_body(before)
new_prefix, new_proof, new_suffix = outside_body(after)
check("everything_before_proof_byte_identical", old_prefix == new_prefix)
check("everything_after_proof_byte_identical", old_suffix == new_suffix)
check("only_target_proof_changed", old_proof != new_proof)
check("no_new_assumptions_or_admissions", not re.search(rb"\b(Axiom|Axioms|Parameter|Parameters|Admitted|admit|Abort)\b", new_proof))
check("same_proof_terminator_counts", before.count(b"Qed.") == after.count(b"Qed."))
check("preserves_nested_bind", b"change(bind\n   (bind(copy0Load" in new_proof)
check("preserves_load_case_split", b"destruct(copy0Load(heap s)(locals s 0)(locals s 3))as[value|error]eqn:Load;" in new_proof)
check("preserves_bound_case_split", b"destruct(bound(add(locals s 2)(locals s 3))(words(heap s)(tier0 0)))eqn:Store;" in new_proof)
check("reduces_bind_after_bound_case_split", b"eqn:Store;\n cbn[bind]in Run;[|discriminate]." in new_proof)
check("no_transparency_changes", not re.search(rb"\b(Opaque|Transparent)\b", new_proof))
check("claims_remain_source_only", all(record[k] is False for k in ["compiler_executed", "kernel_executed", "proof_subprocess_executed", "proof_acceptance", "full_port_complete"]))

print(json.dumps({
    "schema": "pool-copy0-loop-conversion-repair-source-checks-v1",
    "checks": checks,
    "check_count": len(checks),
    "all_passed": all(checks.values()),
    "original_sha256": sha(before),
    "candidate_sha256": sha(after),
    "compiler_executed": False,
    "kernel_executed": False,
    "proof_acceptance": False,
    "full_port_complete": False,
    "limit": "Source bytes and proof shape only; real Rocq replay is required. Canonical-unchanged checks describe the additive draft stage.",
}, indent=2, sort_keys=True))
