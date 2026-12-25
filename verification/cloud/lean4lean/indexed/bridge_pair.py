"""Review named head correspondence over both verified mixed and direct proof pairs."""
import argparse
from collections import Counter
from copy import deepcopy
import json
import lzma
from pathlib import Path

import layers
import many_pair
from head import audit as head
from link import build
from pair import EVIDENCE, require

ARCHIVE = EVIDENCE / "lean4lean-frontbridge-pair-v1.json.xz"
PIN = "4622612b24326cb44cd9e26c82b6a48cd70927e9ba53eaa4d2533fbe09027afd"


def review(side, row, base, front):
    require(set(row) == {"parent", "front", "logs", "objects", "evidence"}, "record")
    require(row["parent"] == build.PINS[side], "indexed parent")
    require(row["front"] == build.FRONT, "front parent")
    expected = build.validate(row["logs"], base, front)
    actual = row["evidence"]
    require(actual == expected and actual["recursive_kernel_checked"] is True and
            actual["proof_acceptance"] is False and actual["full_port_complete"] is False,
            "inventory")
    require(set(row["objects"]) == set(build.MODULES) and
            all(layers.check.digest(v) for v in row["objects"].values()), "object inventory")
    require(sum(map(len, actual["queries"].values())) == 186, "queries")
    for name, value in front["ports"].items():
        require(base["objects"][name] == value, name)


def shared(row):
    return row["objects"], row["evidence"]


def reject_changes(row, base, front):
    def rejects(bad, reason):
        try:
            review(0, bad, base, front)
        except ValueError as exc:
            require(str(exc) == reason, f"unexpected rejection {exc}")
        else:
            raise RuntimeError("undetected change to " + reason)

    for flag in ("recursive_kernel_checked", "full_port_complete", "proof_acceptance"):
        bad = deepcopy(row)
        bad["evidence"][flag] = not bad["evidence"][flag]
        rejects(bad, "inventory")
    rejects(dict(row, parent=build.PINS[1]), "indexed parent")
    rejects(dict(row, front="0"*64), "front parent")
    bad = deepcopy(row)
    bad["objects"].pop("Fast")
    rejects(bad, "object inventory")
    for group, key in (("dependencies", "Front.HeadDecision"),
                       ("dependencies", "Joint.MixedProbe"),
                       ("sources", "Agreement.v")):
        bad = deepcopy(row)
        bad["evidence"][group][key] = "0"*64
        rejects(bad, "inventory")
    for tag, pattern, reason in (
        ("Stable", "Closed under the global context", "Stable"),
        ("kernel", "checking cst:Bridge.Alarm.public\n", "Bridge.Alarm.public"),
        ("kernel", "* Axioms: <none>", "Axioms"),
        ("kernel", "Modules were successfully checked", "completion"),
    ):
        bad = deepcopy(row)
        require(pattern in bad["logs"][tag], pattern)
        bad["logs"][tag] = bad["logs"][tag].replace(pattern, "omitted", 1)
        rejects(bad, reason)
    print("Rejected 9 additional manifest edits and 4 transcript edits.")


def extend(records, direct, controls=False, fresh=()):
    require(build.SHA(ARCHIVE) == PIN, "correspondence archive")
    require(build.SHA(head.ARCHIVE) == build.FRONT, "front archive")
    fronts = head.review()
    left, right = json.loads(lzma.decompress(ARCHIVE.read_bytes()))
    for i, row in enumerate((left, right)):
        review(i, row, records["namedmixed"][i], fronts[i])
    require(left["logs"]["kernel"] != right["logs"]["kernel"], "duplicate kernel transcript")
    require(shared(left) == shared(right), "different correspondence builds")
    for folder in fresh:
        row = json.loads((folder / "record.json").read_text())
        i = build.PINS.index(row["parent"])
        review(i, row, records["namedmixed"][i], fronts[i])
        require(shared(row) == shared(left), "different fresh build")
        for mod, digest in row["objects"].items():
            require(build.SHA(folder / (mod + ".vo")) == digest, mod)
        print("Fresh build matches", folder)
    if controls:
        reject_changes(left, records["namedmixed"][0], fronts[0])
    evidence = left["evidence"]
    counts = Counter(name.split(".")[0] for name in evidence["libraries"])
    print(len(build.MODULES), "correspondence modules, 186 closed queries,",
          len(evidence["libraries"]), "libraries per side", dict(counts))
    print("Counts are separate from the indexed union and direct head checks.")
    print("Recorded transcripts verified. Review alone does not run Rocq.")
    print("full_port_complete=false proof_acceptance=false")
    return left, right


def verify(lean_root=None, controls=False, fresh=()):
    records, direct = many_pair.verify(lean_root, controls)
    return extend(records, direct, controls, fresh)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--fresh", type=Path, action="append", default=[])
    args = parser.parse_args()
    verify(args.lean_root, args.controls, args.fresh)
