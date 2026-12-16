"""Regroup the reports of previously uncompiled drafts and verify byte identity."""
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE.parents[1]))
from rocq_plan_delta import unpack, digest
from rocq_incremental import need

PRIOR = "8d93d3d213833adf11964962e30964fda20be4ce"
LEAVES = ["AguaLPendingWorkerInternerFrame","AguaLPendingWorkerInternerLevel","AguaLPendingWorkerReadback","AguaLPendingWorkerPoolFrame","AguaLPendingWorkerLeafEffects"]
GROUPS = {
    "AguaLPendingSliceReports": ("AguaLPendingSlice",),
    "AguaLPendingFoldReports": ("AguaLPendingGraph", "AguaLPendingPin", "AguaLPendingFold", "AguaLPendingRom"),
    "AguaLPendingCallReports": ("AguaLPendingWorker", "AguaLPendingLocal", "AguaLPendingFailed"),
    "AguaLPendingGuardReports": ("AguaLPending", "ExportValueFvars", "ExportFastValueFvars"),
    "AguaLELFReportAssumptions": ("AguaLELF",),
}


def prior(module):
    return subprocess.check_output(["git", "show", PRIOR + ":rocq/" + module + ".v"], cwd=ROOT)


def selection(name):
    data = (HERE.parent / "agua-elf-request-rows-v1/plan.json").read_bytes()
    for key in ("agua-output-report-v1", name):
        data = unpack(data, json.loads((HERE.parent / key / "delta.json").read_bytes()))[0]
    return json.loads(data)


def original_sources():
    old = selection("agua-local-failure-v1")
    # Only the unpublished compiler inputs in the manifest can be changed.
    picked = (HERE / "drafts.txt").read_text().splitlines()
    need(len(picked) == len(set(picked)) == 79, "draft inventory")
    need(picked == [n for n in old["order"] if n in picked] + LEAVES, "draft order")
    for n in picked:
        original = prior(n)
        if n not in LEAVES:
            need(old["modules"][n]["sha256"] == digest(original), "old pin " + n)
        body, sep, tail = original.partition(b"Print Assumptions")
        need(body.endswith(("End " + n + ".\n").encode()), "unexpected body end " + n)
        names = []
        if sep:
            need(re.fullmatch(rb"\s+(?:\w+\.\w+\s*)+\.\s*", tail), "unexpected report " + n)
            names = tail.strip()[:-1].decode().split()
        yield n, original, body, names


def grouped(rewrite=False):
    planned = {r: ([], []) for r in GROUPS}
    selected = {}
    count = 0
    for n, original, body, names in original_sources():
        source = ROOT / "rocq" / (n + ".v")
        need(source.read_bytes() == (original if rewrite else body), "proof differs " + n)
        selected[n] = body
        group = next(g for g, prefixes in GROUPS.items() if n.startswith(prefixes))
        planned[group][0].append(n)
        planned[group][1].extend(names)
        count += bool(names)
    inventory = set()
    for r, (modules, names) in planned.items():
        need({n.split(".")[0] for n in names} == set(modules), "report scope " + r)
        need(len(set(names)) == len(names) and not inventory.intersection(names), "duplicate name")
        inventory.update(names)
        data = ("(** Check the combined assumptions of these exported theorems. *)\n"
                "From ConLeche Require Import\n  " + "\n  ".join(modules) +
                ".\n\nPrint Assumptions\n  " + "\n  ".join(names) + ".\n").encode()
        selected[r] = data
        print(r, len(modules), "modules,", len(names), "theorems")
    print(len(selected) - len(GROUPS), "original proof bodies,", count, "reports,",
          len(inventory), "qualified names in", len(GROUPS), "groups")
    if rewrite:
        for n in GROUPS:
            need(not (ROOT / "rocq" / (n + ".v")).exists(), "existing report")
        for n, data in selected.items():
            path = ROOT / "rocq" / (n + ".v")
            if not path.exists() or path.read_bytes() != data:
                path.write_bytes(data)
        return
    old = selection("agua-local-failure-v1")
    new = selection(HERE.name)
    for n, data in selected.items():
        entry = new["modules"][n]
        need((ROOT / entry["path"]).read_bytes() == data, "source " + n)
        need(entry["sha256"] == digest(data), "new pin " + n)
        if n in GROUPS:
            need(entry["imports"] == sorted(planned[n][0]), "import coverage " + n)
    for n, entry in old["modules"].items():
        if n in selected:
            entry = dict(entry, sha256=digest(selected[n]))
        need(new["modules"][n] == entry, "changed old entry " + n)
    print(len(old["modules"]), "original modules retained, dependencies unchanged")
    print("Source comparison only. full_port_complete=false")


if __name__ == "__main__":
    grouped()
