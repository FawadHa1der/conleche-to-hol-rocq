#!/usr/bin/env python3
"""Catalog and structurally decode historical HOL exports; never run HOL.

This writes a source-only expectations catalog and a separate decoding report.
It proves neither kernel derivability nor runtime/state correspondence.
"""
import argparse
import ast
import hashlib
import json
from pathlib import Path
import re
import sys


LEDGERS = [
    ("foundation17", 17, 416, "hol-native-foundation17-export-ledger-v1.json", "12c85905d1bc4758c409354df10acb7c301f688da595ad69b26d165bba2ea207"),
    ("checker5", 5, 40, "hol-native-checker5-export-ledger-v1.json", "b0f133b7196b25cc4c6184cda357afd69ee104c91bbe9674d025e23f5cbf33fd"),
    ("base64", 64, 419, "hol-native-base64-export-ledger-v1.json", "c48da7e71add7bac8d38185992ec400e91e463920deeb7ad86634b7784d22f84"),
    ("base32", 32, 440, "hol-native-base32-export-ledger-v1.json", "9a22d86365c026feb3c38de5167c68148c8f3f2e8edc5959cdabf58cf858e8ae"),
    ("checked_parts56", 56, 250, "hol-native-checked-parts56-export-ledger-v1.json", "dee9c85f5de1bff1164fab35c4e2b40371f1aef67145d233533c9321806e09ef"),
    ("static32", 32, 137, "hol-native-static32-warm-attempt1-export-ledger.json", "a3d9d9a5c96f8369596721bd8abd87b1c6f35e4f53064f3178d9cddf5c0ed042"),
    ("static_next32", 32, 134, "hol-native-static-next32-warm-attempt1-export-ledger.json", "703fb1d2923e38fd85cbc3a81d86dcea6851f5c7cd63d702afe1c457a90759d3"),
    ("static_third32", 32, 166, "hol-native-static-third32-warm-attempt1-export-ledger.json", "f27a25901deea8108ca3fe5895c3481d98f437b4f9d718a91ece120b5dcff607"),
    ("static_fourth32", 32, 171, "hol-native-static-fourth32-warm-attempt1-export-ledger.json", "35a2f378ce1952ee130d79b2d9767d2303999a5a090ca9040bf87e3c8897946c"),
    ("relational11", 11, 22, "hol-native-relational11-export-ledger-v1.json", "0b95031341c4dbf709ec84df26dd90761e3b6d37e7d8689c14ff4bcb83e68ced"),
    ("table21", 21, 122, "hol-native-table21-export-ledger-v1.json", "5a284d3853e66628584236f110152c09a1c4c9232fba6f1e866b10adfbeb3563"),
    ("checked_parts4", 4, 9, "hol-native-checked-parts4-warm-attempt2-export-ledger.json", "914595fac6c703882dcaca116e9470583b3d6ec4456cdd209b1f19f11dd9a083"),
    ("promise_protocol", 1, 21, "hol-native-promise-protocol-proof-attempt12-export-ledger.json", "1730e3fb38e6c61c5632aba278d6e54b65d1fb22c998d9bf806e034bb4dda0f5"),
    ("promise_force", 1, 11, "hol-native-promise-force-proof-attempt5-export-ledger.json", "59df81d18fec0e049f59e281a4aaae2c6fcfecfaef1a83ec36d732347b1f534a"),
    ("promise_force_cache", 1, 3, "hol-native-promise-force-cache-proof-attempt1-export-ledger.json", "9671ce01c15dba66348f9f8b7a442f8485cdfb2fa9fe322aba2cfb1d43fd4702"),
    ("dynamic_restore_stage1", 1, 10, "hol-native-dynamic-restore-stage1-proof-attempt1/request/export-ledger.json", "2c821cf7abd21f600dc631a29e936f06f20106d8eb361dd2107e71fb88d9224b"),
]
DECODER = "verification/cloud/evidence/hol-independent-review/decode_foundation_expected.py"
DECODER_SHA = "a030ee8d1d950fbad9b9fbd02ba3f8c1876ae2056ca003e63ad9c40fd84e72d1"
PROJECT = "verification/cloud/hol-project-reconstruction-manifest-v1.json"
PROJECT_SHA = "c56e1db0932ab95f0dc6f937d3f2a1284c9c5a53c7b3b6164b60c16917028ff0"
BASE = "verification/logs/hol-native-base774-feasibility-v1.json"
BASE_SHA = "dcc72fa0eab8fa7729fec89445d05416e90ccf4268fe0b417e062e205e1f243c"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def pinned(repo, relative, expected):
    data = (repo / relative).read_bytes()
    if sha(data) != expected:
        raise ValueError("changed source pin: " + relative)
    return data


def write_new(path, obj):
    with path.open("x") as stream:
        json.dump(obj, stream, indent=2)
        stream.write("\n")


def main():
    if not __debug__:
        raise RuntimeError("decoder assertions require normal Python execution")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--catalog", type=Path, required=True)
    ap.add_argument("--decoding-report", type=Path, required=True)
    args = ap.parse_args()
    if args.catalog.resolve() == args.decoding_report.resolve() or args.catalog.exists() or args.decoding_report.exists():
        raise FileExistsError("use two distinct, fresh output files")
    repo = Path(__file__).resolve().parents[2]
    decoder_source = pinned(repo, DECODER, DECODER_SHA)
    # Reuse only the pinned reviewer's pure decoder class. Do not import the
    # original report script: its module-level code writes frozen evidence.
    tree = ast.parse(decoder_source)
    classes = [n for n in tree.body if isinstance(n, ast.ClassDef) and n.name == "Decoder"]
    if len(classes) != 1:
        raise ValueError("ambiguous decoder source")
    namespace = {}
    exec(compile(ast.Module(body=classes, type_ignores=[]), DECODER, "exec"), namespace)
    decoder = namespace["Decoder"]
    sys.setrecursionlimit(10000)
    baseline = {r["unit"] for r in json.loads(pinned(repo, PROJECT, PROJECT_SHA))["sources"] if r["phase"] == "historical_baseline"}
    base_order = json.loads(pinned(repo, BASE, BASE_SHA))["load_order"]
    pins = {DECODER: DECODER_SHA, PROJECT: PROJECT_SHA, BASE: BASE_SHA}
    all_names = set()
    all_units = set()
    cohorts = []
    total = 0
    total_encoding_bytes = 0
    for cohort, unit_count, export_count, filename, digest in LEDGERS:
        relative = "verification/logs/" + filename
        rows = json.loads(pinned(repo, relative, digest))
        pins[relative] = digest
        if len(rows) != export_count:
            raise ValueError("wrong export count: " + cohort)
        if cohort == "foundation17":
            units = base_order[:17]
            association = "The first17 source units in the pinned base774 load order; foundation/checker names come from their Core_audit and Checker_foundation arrays."
        elif cohort == "checker5":
            units = base_order[17:22]
            association = "The following four installation units and Con_leche in the pinned base774 load order; Complete_* exports are Con_leche submodules."
        elif cohort == "dynamic_restore_stage1":
            units = ["Source_success_refinement"]
            association = "The unqualified stage1 ledger names refer to Source_success_refinement exports."
        else:
            if any("." not in r["name"] for r in rows):
                raise ValueError("missing source module prefix: " + cohort)
            units = sorted({r["name"].split(".", 1)[0] for r in rows})
            association = "Source unit names are the exact qualified export-name prefixes."
        if len(units) != unit_count or set(units) & all_units or not set(units) <= baseline:
            raise ValueError("cohort source partition mismatch: " + cohort)
        all_units.update(units)
        exports = []
        for row in rows:
            name = row["name"]
            if name in all_names or row["hypotheses"] != []:
                raise ValueError("duplicate export name or recorded hypotheses: " + name)
            all_names.add(name)
            encoded = row["conclusion_hex"]
            if not re.fullmatch(r"(?:[0-9a-f]{2})+", encoded):
                raise ValueError("invalid structural encoding hex: " + name)
            raw = bytes.fromhex(encoded)
            if sha(raw) != row["conclusion_sha256"]:
                raise ValueError("wrong conclusion hash: " + name)
            if "expected_hex" in row and (row["expected_hex"] != encoded or row["expected_sha256"] != sha(raw)):
                raise ValueError("historical exact expected/actual conclusion mismatch: " + name)
            term = raw.decode("ascii")
            parser = decoder(term)
            ty, free, _ = parser.term()
            if parser.i != len(term) or ty != ("con", "bool", ()) or free:
                raise ValueError("malformed, nonboolean or open encoded conclusion: " + name)
            exports.append({"name": name, "conclusion_sha256": sha(raw), "encoding_bytes": len(raw)})
            total_encoding_bytes += len(raw)
        total += len(rows)
        cohorts.append({"cohort": cohort, "source_ledger": relative, "source_ledger_sha256": digest,
                        "project_units": units, "unit_association": association,
                        "expected_export_count": len(rows), "ordered_exports": exports})
    if all_units != baseline or len(all_units) != 342 or total != 2371:
        raise ValueError("incomplete historical project/export partition")
    catalog = {"status": "historical_source_only_expectations_not_replayed",
               "full_port_complete": False, "proof_acceptance": False, "HOL_executed": False,
               "historical_registry_units": 446, "project_units_covered": len(all_units),
               "cohort_count": len(cohorts), "expected_export_count": total,
               "cohorts": cohorts, "input_pins": pins,
               "boundary": "Cohort enumeration preserves ledger order within each cohort but is not a runtime load order. Exact kernel replay must additionally establish the axiom, definition, rewrite, type/constant and runtime-dependency contracts. Historical process-control registry members require separate Linux correspondence. These historical expectations alone accept no fresh proof."}
    write_new(args.catalog, catalog)
    report = {"status": "all_historical_expected_encodings_structurally_checked_no_proof_execution",
              "full_port_complete": False, "proof_acceptance": False, "HOL_executed": False,
              "catalog": str(args.catalog.resolve()), "catalog_sha256": sha(args.catalog.read_bytes()),
              "reviewer_decoder_source": DECODER, "reviewer_decoder_source_sha256": DECODER_SHA,
              "generator_sha256": sha(Path(__file__).read_bytes()), "input_pins": pins,
              "cohort_count": len(cohorts), "project_units_covered": len(all_units),
              "export_count": total, "structural_encoding_bytes_decoded": total_encoding_bytes,
              "all_names_unique": True, "all_recorded_hypotheses_empty": True,
              "all_recorded_conclusion_hashes_match": True, "all_encodings_fully_decoded": True,
              "all_applications_well_typed": True, "all_conclusions_bool": True,
              "all_conclusions_term_closed": True,
              "scope": "Reused the pinned independent foundation decoder class to check all16 historical cohorts. This checks grammar/types/free variables of expected terms, not derivability, fresh HOL objects or actual kernel execution."}
    write_new(args.decoding_report, report)
    print(json.dumps({k: report[k] for k in ("status", "cohort_count", "project_units_covered", "export_count")}))


if __name__ == "__main__":
    main()
