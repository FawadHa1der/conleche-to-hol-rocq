#!/usr/bin/env python3
"""Recover the exact historical 774-source compile namespace, without compiling.

The 774 sources include interface support beyond the 342 project units in the
historically accepted native runtime. Compiling support is not proof execution
and does not authorize linking its additional theorem initializers.
"""
import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import re
import subprocess


PINS = {
    "verification/logs/hol-native-base774-feasibility-v1.json": "dcc72fa0eab8fa7729fec89445d05416e90ccf4268fe0b417e062e205e1f243c",
    "verification/logs/hol-corrected-foundation-prelude-checkpoint.json": "c6675d2d368e677c0e2bf3a9700fb8576f5661e3ec35e0d7750694537eb866fe",
    "hol-light/build_foundation.sh": "c05f38bf04cc6861f5af3090f68f7db8484d5a9eeade21b7df0b8baba47febd4",
}
SCRIPT_COMMIT = "370dd04047de7f299e3fa42a9194537b9a7584d8"
SCRIPT_SHA = "c1a420ac6b4a17152d3f5546925c0f05314d323d217484dd7f75c089cb487df9"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def loop_units(text, variable):
    matches = re.findall(r"^\s*for " + re.escape(variable) + r" in ([A-Za-z0-9_ ]+); do$", text, re.M)
    if len(matches) != 1:
        raise ValueError("missing or ambiguous static loop: " + variable)
    units = matches[0].split()
    if len(units) != len(set(units)):
        raise ValueError("duplicate units: " + variable)
    return units


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--project-manifest", type=Path, required=True)
    ap.add_argument("--output", type=Path, required=True)
    args = ap.parse_args()
    if args.output.exists():
        raise FileExistsError("preserve existing evidence; choose a new output")
    repo = Path(__file__).resolve().parents[2]
    for relative, expected in PINS.items():
        if sha((repo / relative).read_bytes()) != expected:
            raise ValueError("changed historical pin: " + relative)
    script = subprocess.check_output(["git", "show", SCRIPT_COMMIT + ":hol-light/verify.sh"], cwd=repo)
    if sha(script) != SCRIPT_SHA:
        raise ValueError("historical verify.sh differs from sealed snapshot")
    checkpoint = json.loads((repo / "verification/logs/hol-corrected-foundation-prelude-checkpoint.json").read_text())
    if checkpoint["build_snapshots_sha256"]["verify.sh.snapshot"] != SCRIPT_SHA:
        raise ValueError("historical script is not the sealed snapshot")
    foundation = loop_units((repo / "hol-light/build_foundation.sh").read_text(), "module")
    frontend = loop_units(script.decode(), "frontend_module")
    catalog = json.loads((repo / "verification/logs/hol-native-base774-feasibility-v1.json").read_text())
    original_order = catalog["load_order"]
    if foundation + ["Con_leche"] + frontend != original_order + ["Compute_runtime", "Level_compare_tests", "Scan_tests"]:
        raise ValueError("recipe does not exactly reconstruct original 774 order")
    if len(original_order) != 774 or len(set(original_order)) != 774:
        raise ValueError("wrong historical catalog size")
    rows = {r["unit"]: r for r in catalog["rows"]}
    if set(rows) != set(original_order):
        raise ValueError("catalog row/order mismatch")
    project = json.loads(args.project_manifest.read_text())
    if project["status"] != "source_and_historical_runtime_metadata_only_not_compile_or_proof_ready" or project["full_port_complete"]:
        raise ValueError("unexpected project metadata boundary")
    baseline = {r["unit"]: r for r in project["sources"] if r["phase"] == "historical_baseline"}
    if len(baseline) != 342:
        raise ValueError("unexpected baseline project count")
    index = defaultdict(list)
    for directory in (repo / "hol-light", repo / "verification/logs"):
        for path in directory.rglob("*.ml"):
            index[sha(path.read_bytes())].append(str(path.relative_to(repo)))
    compile_rows = []
    foundation_opens = ["Hol_loader", "Hol_fast"]
    frontend_opens = ["Hol_loader", "Hol_fast", "Con_leche"]
    for unit in original_order:
        digest = rows[unit]["artifacts"]["ml"]["sha256"]
        matches = sorted(index[digest], key=lambda p: (not p.startswith("hol-light/"), len(p), p))
        if not matches:
            raise ValueError("missing exact source: " + unit)
        if unit in baseline and baseline[unit]["sha256"] != digest:
            raise ValueError("baseline source/catalog disagreement: " + unit)
        if unit in foundation:
            opens = list(foundation_opens)
            scope = {"group": "foundation", "prior_units_count": len(foundation_opens) - 2}
            foundation_opens.append(unit)
        elif unit == "Con_leche":
            opens = ["Hol_loader", "Hol_fast"]
            scope = {"group": "core_only", "prior_units_count": 0}
        else:
            opens = list(frontend_opens)
            scope = {"group": "frontend", "prior_units_count": len(frontend_opens) - 3}
            frontend_opens.append(unit)
        compile_rows.append({"unit": unit, "source": matches[0], "source_sha256": digest,
                             "filename": unit.lower() + ".ml", "command_line_open_scope": scope,
                             "ordered_opens_json_sha256": sha(json.dumps(opens, separators=(",", ":")).encode()),
                             "in_historical_native_project_baseline": unit in baseline,
                             "runtime_link_authorized_by_this_manifest": False})
    extras = [r for r in project["sources"] if r["unit"] not in rows]
    result = {
        "status": "exact_historical_774_compile_namespace_recovered_no_compiler_or_HOL_execution",
        "full_port_complete": False, "proof_acceptance": False,
        "historical_script_git_commit": SCRIPT_COMMIT, "historical_script_sha256": SCRIPT_SHA,
        "pinned_historical_inputs": PINS,
        "project_manifest": str(args.project_manifest.resolve()),
        "project_manifest_sha256": sha(args.project_manifest.read_bytes()),
        "namespace_scopes": {
            "core_only": {"base_opens": ["Hol_loader", "Hol_fast"], "append_order": []},
            "foundation": {"base_opens": ["Hol_loader", "Hol_fast"], "append_order": foundation},
            "frontend": {"base_opens": ["Hol_loader", "Hol_fast", "Con_leche"], "append_order": frontend[:-3]},
        },
        "scope_expansion": "For each source, append namespace_scopes[group].append_order[:prior_units_count] to that group's base_opens, retaining order. The expanded JSON array with compact separators must match ordered_opens_json_sha256.",
        "compile_support_sources": compile_rows,
        "compile_support_source_count": len(compile_rows),
        "baseline_runtime_members_in_compile_support": sum(r["in_historical_native_project_baseline"] for r in compile_rows),
        "additional_project_source_count": len(extras),
        "additional_project_sources_pending_namespace_review": [{"unit": r["unit"], "source": r["source"], "source_sha256": r["sha256"], "phase": r["phase"]} for r in extras],
        "boundary": [
            "The exact original cumulative -open lists are reconstructed only for the 774 catalog sources.",
            "All sources have exact bytes; fresh inferred Linux interfaces must form one consistent generation.",
            "Additional source namespace/compile recipes remain to review; historical runtime dependencies alone do not establish complete compiler dependencies.",
            "Do not link or initialize the extra interface-support proof objects without a separately reviewed proof and state-audit recipe.",
            "Only actual audited replay can re-establish the historical 446 registry correspondence or accept prospective stage2."
        ],
    }
    with args.output.open("x") as stream:
        json.dump(result, stream, indent=2)
        stream.write("\n")
    print(json.dumps({k: result[k] for k in ("status", "compile_support_source_count", "baseline_runtime_members_in_compile_support", "additional_project_source_count")}))


if __name__ == "__main__":
    main()
