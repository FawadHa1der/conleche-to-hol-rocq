#!/usr/bin/env python3
"""Pure repository metadata check; no native/proof calls or external path follows."""
from pathlib import Path, PurePosixPath
import gzip
import hashlib
import json
import stat

ROOT = Path(__file__).absolute().parents[4]
OUT = Path(__file__).absolute().parent
PACKET = "verification/cloud/evidence/native-tool-observer-interface-v1/"
DESIGN = "verification/cloud/native-tool-observer-interface-design-v1.json"
DOCUMENT = "verification/cloud/NATIVE_TOOL_OBSERVER_INTERFACE_V1.md"
MANIFEST = PACKET + "manifest.json"
EXPECTED = {
    DOCUMENT: "8110b69c0e93dc74a0f76415f2d35e838f0ae548422ce9e64e5abe1f4af2ecc2",
    DESIGN: "e596b94cfec869687d3f44a6cdce047beff47dff79ce9543c6c28ed46b87f77d",
    MANIFEST: "24d68326794955187d947ebec345ae9e4b91e1dff964bbdb1b3f123ba2288fd6",
}
inputs = {}
buffers = {}


def record(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def read_repo(name):
    p = PurePosixPath(name)
    assert not p.is_absolute() and all(x not in (".", "..") for x in p.parts)
    current = ROOT
    for part in p.parts:
        current /= part
        mode = current.lstat().st_mode
        assert not stat.S_ISLNK(mode), name
    assert stat.S_ISREG(current.lstat().st_mode), name
    data = current.read_bytes()
    if name in inputs:
        assert inputs[name] == record(data), ("changed input", name)
    inputs[name] = record(data)
    buffers[name] = data
    return data


def parsed(name):
    return json.loads(read_repo(name))


for name, sha in EXPECTED.items():
    assert record(read_repo(name))["sha256"] == sha, name
design = json.loads(buffers[DESIGN])
manifest = json.loads(buffers[MANIFEST])
for name, wanted in manifest["files"].items():
    assert record(read_repo(PACKET + name)) == wanted, name
for name in (DESIGN, DOCUMENT):
    assert buffers[name] == buffers[PACKET + PurePosixPath(name).name]
for name, wanted in design["repository_pins"].items():
    assert name == wanted["path"]
    assert record(read_repo(name)) == {k: wanted[k] for k in ("bytes", "sha256")}
acquisition = parsed(PACKET + "source-acquisition.json")
inventories = {}
for name, wanted in acquisition["inventory_metadata"].items():
    assert record(read_repo(name)) == wanted, name
    inventories[PurePosixPath(name).name.split("-inventory")[0]] = json.loads(
        gzip.decompress(buffers[name]))
source_counts = {"conleche": 0, "conagua": 0}
source_by_snapshot = {}
# Original external paths and inventory keys are strings only, never filesystem paths.
for ignored_original_path, row in acquisition["sources"].items():
    name = row["snapshot"]
    assert name.startswith(PACKET + "sources/" + row["project"] + "/")
    assert name.endswith("/" + row["relative_source"])
    assert record(read_repo(name)) == {k: row[k] for k in ("bytes", "sha256")}
    inventory_row = inventories[row["project"]][row["inventory_key"]]
    assert inventory_row["sha256"] == row["sha256"]
    assert inventory_row["size"] == row["bytes"]
    source_counts[row["project"]] += 1
    source_by_snapshot[name] = row
for anchor in design["source_definition_anchors"]:
    row = source_by_snapshot[anchor["snapshot"]]
    assert row["project"] == anchor["project"]
    assert row["source_commit"] == anchor["commit"]
    assert row["sha256"] == anchor["sha256"]
    line = buffers[anchor["snapshot"]].decode().splitlines()[anchor["line"] - 1]
    assert anchor["definition"] in line, anchor
assert source_counts == {"conleche": 27, "conagua": 27}
assert len(manifest["files"]) == 58
assert len(design["source_definition_anchors"]) == 96
projection = parsed("verification/cloud/evidence/native-helper-setup-source-projection-v1/summary-v1.json")
fixed = design["raw_schema"]["fixed_nonlocal_name_lists"]
for workspace in projection["workspaces"]:
    assert fixed[workspace["version"]] == workspace["nonlocal_import_names"]
types = design["raw_schema"]["types"]
assignments = types["EnvProjection"]["assignments"]["exact_selected_linux_name_order"]
observed = types["Environment"]["exact_names_order"]
missing = [name for name in assignments if name not in observed]
assert missing == ["LAKE_CACHE_KEY", "LAKE_CACHE_ARTIFACT_ENDPOINT",
                   "LAKE_CACHE_REVISION_ENDPOINT", "LAKE_CACHE_SERVICE"]
assert design["raw_schema"]["lake_child_additional_fields"] == {}
source_lines = {}
for project in source_counts:
    name = PACKET + "sources/" + project + "/lake/Lake/Config/Env.lean"
    source_lines[project] = {}
    for key in missing:
        occurrences = [(i, line.strip()) for i, line in
                       enumerate(buffers[name].decode().splitlines(), 1)
                       if '("' + key + '",' in line]
        assert len(occurrences) == 1, (project, key, occurrences)
        source_lines[project][key] = {"line": occurrences[0][0], "text": occurrences[0][1]}
# Synthetic indistinguishability examples only; this does not run or test an observer.
synthetic = []
for name in missing:
    absent = {key: None for key in set(observed + assignments)}
    changed = dict(absent, **{name: "SYNTHETIC-SET-VALUE"})
    synthetic.append({"unobserved_variable": name,
                      "different_full_maps": absent != changed,
                      "same_closed_B_projection":
                          [(k, absent[k]) for k in observed] ==
                          [(k, changed[k]) for k in observed]})
before = dict(inputs)
for name in tuple(inputs):
    read_repo(name)
assert before == inputs
result = {
    "schema": "native_tool_observer_independent_design_metadata_v1",
    "scope": "repository source and saved metadata only; synthetic maps are not live observations",
    "candidate_identity_verified": True,
    "manifest_files_verified": len(manifest["files"]),
    "source_snapshots_verified": source_counts,
    "source_definition_anchors_verified": len(design["source_definition_anchors"]),
    "repository_pins_verified": len(design["repository_pins"]),
    "saved_inventory_metadata_verified": len(inventories),
    "nonlocal_lists_match_frozen_projection": {k: len(v) for k, v in fixed.items()},
    "input_hashes_unchanged_after_check": True,
    "inputs": inputs,
    "forwarding_schema_complete": False,
    "unobserved_source_emitted_assignments": missing,
    "source_emission_anchors": source_lines,
    "synthetic_projection_ambiguities": synthetic,
    "design_cleared": False,
    "actual_observation": False,
    "native_or_proof_commands_run": False,
    "execution_authorized": False,
    "resource_approved": False,
    "runtime_acceptance": False,
    "proof_acceptance": False,
    "full_port_complete": False,
}
(OUT / "metadata-check.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
print(json.dumps({k: v for k, v in result.items() if k != "inputs"}, sort_keys=True))
