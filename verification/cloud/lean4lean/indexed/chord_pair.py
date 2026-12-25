"""Review the paired Chord kernel logs and their complete historical ancestry."""
import argparse
from collections import Counter
from copy import deepcopy
import json
import lzma
from pathlib import Path

import bridge_pair
import layers
import many_pair
import spectrum_pair
from head import audit as head
import live_pair
from depth import audit as depth
import peel_pair
import slots_pair
import forty_pair
import zeta_pair
import beta_pair
import total_pair
import relay_pair
import least_pair
import weave_pair
from chord import build
from pair import EVIDENCE, require

ARCHIVE = EVIDENCE / "lean4lean-chord-pair-v1.json.xz"
PIN = "611bc0c77f23a7d2d13dea04cf798caef59866944613b2638753db6413315622"


def review(side, row, *ancestors):
    ancestry = build.ancestry(side)
    require(set(row) == ancestry.keys() | {"objects", "logs", "evidence"}, "fields")
    for key, value in ancestry.items():
        require(row[key] == value and type(row[key]) is type(value), key)
    expected = build.validate(row["logs"], *ancestors)
    data = row["evidence"]
    require(data == expected and data["proof_acceptance"] is False and
            data["full_port_complete"] is False and data["recursive_kernel_checked"] is True,
            "evidence")
    require(sum(map(len, data["queries"].values())) == 64, "query count")
    require(set(row["objects"]) == set(build.MODULES) and
            all(layers.check.digest(x) for x in row["objects"].values()), "objects")


def controls(row, ancestors):
    def reject(change, why):
        bad = deepcopy(row)
        change(bad)
        try:
            review(0, bad, *ancestors)
        except ValueError as exc:
            require(str(exc) == why, "unexpected rejection " + repr(exc))
        else:
            raise RuntimeError("undetected change to " + why)

    for key in ("parent", "bridge", "count", "live", "depth", "peel", "slots", "forty", "zeta",
                "total", "beta", "relay", "least", "weave", "bytecode_compiler"):
        reject(lambda x: x.update({key: None}), key)
    for key in ("proof_acceptance", "full_port_complete", "recursive_kernel_checked"):
        reject(lambda x: x["evidence"].update({key: not x["evidence"][key]}), "evidence")
    reject(lambda x: x["objects"].pop("Chord/Classify"), "objects")
    reject(lambda x: x["evidence"]["sources"].update({"Chord/Triple.v": "0"*64}), "evidence")
    reject(lambda x: x["evidence"]["dependencies"].pop("Weave.Stretch"), "evidence")
    for key, marker, why in (
        ("Chord/Action", "Closed under the global context", "Chord/Action"),
        ("kernel", "Modules were successfully checked", "completion"),
        ("kernel", "Checking library: Chord.Higher\n", "targets"),
        ("kernel", "  checking cst:Chord.Triple.exact\n", "Chord.Triple.exact"),
        ("kernel", "  checking cst:Chord.Triple.linear\n", "Chord.Triple.linear"),
        ("kernel", "  checking cst:Chord.NumeralStep.spine\n", "Chord.NumeralStep.spine"),
        ("kernel", "  checking cst:Chord.Action.advance\n", "Chord.Action.advance"),
        ("kernel", "  checking cst:Chord.Action.iter\n", "Chord.Action.iter"),
        ("kernel", "  checking cst:Chord.Growth.repeat_action\n", "Chord.Growth.repeat_action"),
        ("kernel", "  checking cst:Chord.Growth.tower\n", "Chord.Growth.tower"),
        ("kernel", "  checking cst:Chord.Growth.apply_to_variable\n", "Chord.Growth.apply_to_variable"),
        ("kernel", "  checking cst:Chord.Rank.exact\n", "Chord.Rank.exact"),
        ("kernel", "  checking cst:Chord.Rank.minimum\n", "Chord.Rank.minimum"),
        ("kernel", "  checking cst:Chord.Execute.rounds\n", "Chord.Execute.rounds"),
        ("kernel", "  checking cst:Chord.Execute.public\n", "Chord.Execute.public"),
        ("kernel", "  checking cst:Chord.Classify.realizes\n", "Chord.Classify.realizes"),
        ("kernel", "  checking cst:Chord.Classify.exact\n", "Chord.Classify.exact"),
        ("kernel", "  checking cst:Chord.Classify.minimum\n", "Chord.Classify.minimum"),
        ("kernel", "  checking cst:Chord.Classify.witness\n", "Chord.Classify.witness"),
        ("kernel", "  checking cst:Chord.Higher.exact\n", "Chord.Higher.exact"),
        ("kernel", "  checking cst:Chord.Higher.linear\n", "Chord.Higher.linear"),
        ("kernel", "  checking cst:Chord.Higher.public\n", "Chord.Higher.public"),
        ("kernel", "  checking cst:Chord.Higher.cutoff\n", "Chord.Higher.cutoff"),
        ("kernel", "* Axioms: <none>", "Axioms"),
    ):
        require(marker in row["logs"][key], marker)
        reject(lambda x: x["logs"].update({key: x["logs"][key].replace(marker, "", 1)}), why)
    print("Rejected 21 manifest changes and 24 transcript changes.")


def compare(rows, parents):
    require(len(rows) == 2, "pair size")
    for side, (row, ancestors) in enumerate(zip(rows, parents, strict=True)):
        review(side, row, *ancestors)
    left, right = rows
    require(left["logs"]["kernel"] != right["logs"]["kernel"], "duplicate transcript")
    require(bridge_pair.shared(left) == bridge_pair.shared(right), "different outputs")
    libs = left["evidence"]["libraries"]
    print("Chord", len(left["objects"]), "modules, 64 queries,", len(libs),
          "libraries per side", dict(Counter(x.split(".")[0] for x in libs)))


def extend(records, bridges, spectra, lives, peels, slots, forty, zeta, total, beta, relay, least, weave,
           check_controls=False, fresh=()):
    require(build.SHA(ARCHIVE) == PIN, "chord digest")
    rows = json.loads(lzma.decompress(ARCHIVE.read_bytes()))
    require(build.SHA(depth.ARCHIVE) == build.parent.parent.parent.parent.zeta.forty.slots.peel.DEPTH, "depth digest")
    budgets = json.loads(lzma.decompress(depth.ARCHIVE.read_bytes()))
    parents = list(zip(records["namedmixed"], head.review(), bridges,
                       *(spectra[key] for key in build.parent.parent.parent.parent.zeta.forty.slots.peel.SERIES), lives, budgets,
                       peels, slots, forty, zeta, total, beta, relay, least, weave, strict=True))
    compare(rows, parents)
    if check_controls:
        controls(rows[0], parents[0])
    for folder in fresh:
        row = json.loads((folder / "record.json").read_text())
        i = build.PINS.index(row["parent"])
        review(i, row, *parents[i])
        require(bridge_pair.shared(row) == bridge_pair.shared(rows[i]), "fresh outputs")
        for name, digest in row["objects"].items():
            for suffix, want in ((".vo", digest), (".v", row["evidence"]["sources"][name + ".v"])):
                path = folder / (name + suffix)
                require(not path.is_symlink() and build.SHA(path) == want, name + suffix)
        for name, transcript in row["logs"].items():
            require((folder / (name + ".log")).read_text() == transcript, name)
        print("Fresh build matches", folder)
    print("Review alone does not execute Rocq.")
    print("full_port_complete=false proof_acceptance=false")
    return rows


def verify(lean_root=None, check_controls=False, fresh=()):
    records, direct = many_pair.verify(lean_root, check_controls)
    bridges = bridge_pair.extend(records, direct, check_controls)
    spectra = spectrum_pair.extend(records, bridges, check_controls)
    lives = live_pair.extend(records, bridges, spectra, check_controls)
    depth.verify(check_controls)
    peels = peel_pair.extend(records, bridges, spectra, lives, check_controls)
    slots = slots_pair.extend(records, bridges, spectra, lives, peels, check_controls)
    forty = forty_pair.extend(records, bridges, spectra, lives, peels, slots, check_controls)
    zeta = zeta_pair.extend(records, bridges, spectra, lives, peels, slots, forty, check_controls)
    args = records, bridges, spectra, lives, peels, slots, forty, zeta
    total = total_pair.extend(*args, check_controls)
    beta = beta_pair.extend(*args, check_controls)
    relay = relay_pair.extend(*args, total, beta, check_controls)
    least = least_pair.extend(*args, total, beta, relay, check_controls)
    weave = weave_pair.extend(*args, total, beta, relay, least, check_controls)
    return extend(*args, total, beta, relay, least, weave, check_controls, fresh)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--fresh", type=Path, action="append", default=[])
    args = parser.parse_args()
    verify(args.lean_root, args.controls, args.fresh)
