#!/usr/bin/env python3
"""Read-only fresh core receipt and independently decoded ledger review.

This review does not execute OCaml/HOL and never accepts project proofs.
"""
import argparse
import hashlib
import json
from pathlib import Path
import sys

from rebuild_hol_foundation import verify_core_result


class CoreDecoder:
    def __init__(self, text, types, constants=None):
        self.text = text
        self.i = 0
        self.types = types
        self.constants = constants

    def take(self):
        if self.i >= len(self.text):
            raise ValueError("truncated core encoding")
        char = self.text[self.i]
        self.i += 1
        return char

    def require(self, char):
        if self.take() != char:
            raise ValueError("bad core encoding delimiter")

    def number(self):
        start = self.i
        while self.i < len(self.text) and self.text[self.i].isdigit():
            self.i += 1
        if self.i == start:
            raise ValueError("missing encoding length/arity")
        return int(self.text[start:self.i])

    def atom(self):
        length = self.number()
        self.require(":")
        value = self.text[self.i:self.i + length]
        if len(value) != length:
            raise ValueError("truncated encoding atom")
        self.i += length
        return value

    def ty(self):
        kind = self.take()
        name = self.atom()
        if kind == "v":
            return ("v", name)
        if kind != "t":
            raise ValueError("unknown type encoding")
        arity = self.number()
        if self.types.get(name) != arity:
            raise ValueError("type constructor absent or wrong arity: " + name)
        self.require("[")
        arguments = tuple(self.ty() for _ in range(arity))
        self.require("]")
        return ("t", name, arguments)

    def term(self):
        kind = self.take()
        if kind in ("V", "C"):
            name = self.atom()
            ty = self.ty()
            if kind == "C":
                if self.constants is None or name not in self.constants:
                    raise ValueError("unknown constant: " + name)
                match_type(self.constants[name], ty, {})
            return ty, ({(name, ty)} if kind == "V" else set()), (kind, name, ty)
        if kind not in ("A", "L"):
            raise ValueError("unknown term encoding")
        left_ty, left_free, left = self.term()
        right_ty, right_free, right = self.term()
        if kind == "A":
            if left_ty[:2] != ("t", "fun") or len(left_ty[2]) != 2 or left_ty[2][0] != right_ty:
                raise ValueError("ill-typed encoded application")
            return left_ty[2][1], left_free | right_free, (kind, left, right)
        if left[0] != "V":
            raise ValueError("abstraction binder is not a variable")
        return ("t", "fun", (left_ty, right_ty)), right_free - {(left[1], left_ty)}, (kind, left, right)

    def end(self):
        if self.i != len(self.text):
            raise ValueError("trailing core encoding")


def match_type(pattern, instance, substitution):
    if pattern[0] == "v":
        old = substitution.setdefault(pattern[1], instance)
        if old != instance:
            raise ValueError("constant type variable instantiated inconsistently")
        return
    if pattern[:2] != instance[:2] or len(pattern[2]) != len(instance[2]):
        raise ValueError("constant occurrence has invalid instance type")
    for left, right in zip(pattern[2], instance[2]):
        match_type(left, right, substitution)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--core-build", type=Path, required=True)
    ap.add_argument("--prefix", type=Path, required=True)
    ap.add_argument("--report", type=Path, required=True)
    args = ap.parse_args()
    if args.report.exists():
        raise FileExistsError("preserve earlier review; choose a fresh report path")
    sys.setrecursionlimit(10000)
    core = args.core_build.resolve(strict=True)
    result = verify_core_result(core, args.prefix.resolve(strict=True))
    ledger = json.loads((core / "core-ledger.json").read_text())
    types = {bytes.fromhex(name).decode("ascii"): int(arity)
             for _, name, arity in ledger["registries"]["CLOUD_HOL_TYPE"]}
    constants = {}
    for _, name, encoded in ledger["registries"]["CLOUD_HOL_CONSTANT"]:
        parser = CoreDecoder(bytes.fromhex(encoded).decode("ascii"), types)
        constants[bytes.fromhex(name).decode("ascii")] = parser.ty()
        parser.end()
    counts = {}
    open_counts = {}
    for kind, rows in ledger["terms"].items():
        counts[kind] = len(rows)
        open_counts[kind] = 0
        for row in rows:
            parser = CoreDecoder(row["term_encoding"], types, constants)
            ty, free, term = parser.term()
            parser.end()
            if ty != ("t", "bool", ()) or len(free) != row["free_variables"]:
                raise ValueError("ledger proposition type or free-variable count mismatch")
            open_counts[kind] += bool(free)
            if kind == "PROOF":
                # Decode the runtime witness as equality of the same bool identity
                # abstraction, independently of the ML marker check.
                identity = ("L", ("V", "x", ("t", "bool", ())), ("V", "x", ("t", "bool", ())))
                if free or term[0] != "A" or term[1][0] != "A" or term[1][1][:2] != ("C", "=") or term[1][2] != identity or term[2] != identity:
                    raise ValueError("unexpected closed reflexivity witness")
    commands = []
    for entry in result["commands"]:
        receipt = json.loads((Path(entry["attempt"]) / "receipt.json").read_text())
        commands.append({"label": entry["label"], "receipt_sha256": entry["receipt_sha256"],
                         "attempt": entry["attempt"], "exit_code": receipt["exit_code"],
                         "elapsed_seconds": receipt["elapsed_seconds"],
                         "sampled_peak_group_rss_bytes": receipt["sampled_peak_group_rss_bytes"],
                         "minimum_headroom_bytes": receipt["minimum_headroom_bytes"]})
    report = {"status": "fresh_core_command_chain_and_decoded_kernel_ledger_review_passed",
              "core_build": str(core), "bootstrap_result_sha256": digest(core / "bootstrap-result.json"),
              "core_ledger_sha256": digest(core / "core-ledger.json"),
              "review_script_sha256": digest(Path(__file__)), "command_count": len(commands), "commands": commands,
              "term_counts": counts, "terms_with_free_variables": open_counts,
              "type_registry_count": len(types), "constant_registry_count": len(constants),
              "exact_receipt_source_object_executable_chain_verified": True,
              "all_terms_fully_decoded_and_well_typed": True,
              "all_constants_have_valid_registered_type_instances": True,
              "all_recorded_free_variable_counts_recomputed": True,
              "closed_bool_identity_reflexivity_witness_verified": True,
              "full_port_complete": False, "port_proof_acceptance": False,
              "scope": "Read-only verification of the actual fresh core bootstrap and its fixed source-axiom auditor. No project baseline, registry446, stage2 or full-port acceptance; this review launches no compiler/HOL process."}
    with args.report.open("x") as stream:
        json.dump(report, stream, indent=2)
        stream.write("\n")
    print(json.dumps({k: report[k] for k in ("status", "command_count", "term_counts", "type_registry_count", "constant_registry_count")}))


if __name__ == "__main__":
    main()
