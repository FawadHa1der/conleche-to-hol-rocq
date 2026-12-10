"""Freeze exact repository evidence paths; never inspect originals or invoke Git."""
from pathlib import Path, PurePosixPath
import hashlib
import json
import os
import stat

ROOT = Path(__file__).absolute().parents[4]
BASE = "verification/cloud/evidence/native-explicit-e7-literal-closure-stage-supplement-v1"
AUTHOR = "verification/cloud/evidence/native-explicit-e7-literal-source-closure-v18"
PEER = "verification/cloud/evidence/native-explicit-e7-literal-source-closure-independent-v1"
REVIEW = "verification/cloud/native-explicit-e7-literal-source-closure-root-source-review-v1.json"
TERMINAL = "verification/cloud/evidence/native-explicit-e7-literal-source-closure-independent-freeze-terminal-v1.json"
CORRECTION = "verification/cloud/evidence/root-e7-closure-review-freeze-path-correction-v1.json"
CLARIFICATION = "verification/cloud/evidence/root-e7-closure-review-failure-output-clarification-v1.json"
EXPECTED = {
    AUTHOR + "/manifest.json": "726fa2aa1bb3b911365c45b6b2f38ec6eb54f507a240bfe94bc3e51dbafaad2a",
    PEER + "/manifest.json": "5cce08147f47fa51ef237d6378cfe2aa740a471894f4f1a7aaae65397104d1f4",
    PEER + "/freeze.json": "3b232821780cfccea696bceb5362d4fa3550fb102580fcc6b220673c8a65b46f",
    TERMINAL: "021e3574fe497366d1c3323581fdd08acefc7eae768b215a5904e916f83807f0",
    REVIEW: "2311c7bbb9788ca1687a3fad168adf46015418b117687960dadb958bca6495c6",
    CORRECTION: "ac7b22a541c241d7f568d5951913f13aee2688ecc6e5bba3e2a1533e37c0af6a",
    CLARIFICATION: "7bafce3defcdb9ab99daa8ff00ccdbf59af8a6da97ad476e3cd20e1c42e78f68",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def safe_path(name):
    p = PurePosixPath(name)
    require(str(p) == name and not p.is_absolute(), "noncanonical path")
    require(p.parts[:2] == ("verification", "cloud"), "outside evidence scope")
    require(all(v not in ("", ".", "..") for v in p.parts), "unsafe component")
    require("\n" not in name and "\x00" not in name, "unsafe separator")
    cursor = ROOT
    for component in p.parts:
        cursor = cursor / component
        require(not stat.S_ISLNK(os.lstat(cursor).st_mode), "symlink rejected")
    require(stat.S_ISREG(os.lstat(cursor).st_mode), "not a regular file")
    return cursor


def data(name):
    return safe_path(name).read_bytes()


def digest(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}


def checked(name, expected=None):
    raw = data(name)
    row = digest(raw)
    if expected is not None:
        require(row == expected, "byte/hash mismatch: " + name)
    if name in EXPECTED:
        require(row["sha256"] == EXPECTED[name], "authority mismatch: " + name)
    return raw, row


def encode(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()


def create(name, raw):
    target = ROOT / name
    with target.open("xb") as stream:
        stream.write(raw)
    return digest(raw)


def main():
    authority = {name: checked(name)[1] for name in EXPECTED}
    author = json.loads(data(AUTHOR + "/manifest.json"))
    author_files = json.loads(data(AUTHOR + "/files.json"))["files"]
    expected_author = dict(author_files)
    require(not set(expected_author) & set(author["metadata_files"]), "author overlap")
    expected_author.update(author["metadata_files"])
    expected_author[AUTHOR + "/manifest.json"] = authority[AUTHOR + "/manifest.json"]
    raw_stage = data(AUTHOR + "/stage-paths.nul")
    require(raw_stage.endswith(b"\0"), "author missing terminal NUL")
    author_paths = [s.decode("utf-8") for s in raw_stage[:-1].split(b"\0")]
    require(author_paths == sorted(set(author_paths)), "author order/duplicates")
    require(len(author_paths) == 87 and set(author_paths) == set(expected_author), "author membership")
    peer = json.loads(data(PEER + "/manifest.json"))
    expected_peer = dict(peer["files"])
    require(len(expected_peer) == 12, "peer payload count")
    for name in (PEER + "/manifest.json", PEER + "/freeze.json", TERMINAL):
        require(name not in expected_peer, "peer overlap")
        expected_peer[name] = authority[name]
    require(len(expected_peer) == 15 and not set(expected_peer) & set(expected_author), "peer membership")
    root_review = json.loads(data(REVIEW))
    require(root_review["source_closure_review_passed"] is True, "root source clearance missing")
    for key in ("execution_authorization", "proof_acceptance", "runtime_acceptance", "full_port_complete"):
        require(root_review[key] is False, "unexpected actual acceptance")
    selected = dict(expected_author)
    selected.update(expected_peer)
    selected[CORRECTION] = authority[CORRECTION]
    # Historical absolute labels are only compared as strings, never dereferenced.
    for name, row in selected.items():
        require(root_review["checked_files"].get(str(ROOT / name)) == row["sha256"], "root reviewed pin mismatch")
    selected[REVIEW] = authority[REVIEW]
    selected[CLARIFICATION] = authority[CLARIFICATION]
    require(len(selected) == 105, "selected existing count")
    for name, row in selected.items():
        checked(name, row)
    existing_bytes = sum(v["bytes"] for v in selected.values())
    own = (BASE + "/freeze_stage.py", BASE + "/preparation-history.json")
    for name in own:
        selected[name] = checked(name)[1]
    selected = dict(sorted(selected.items()))
    files_name = BASE + "/files.json"
    nul_name = BASE + "/stage-paths.nul"
    manifest_name = BASE + "/manifest.json"
    freeze_name = BASE + "/freeze.json"
    final_names = sorted([*selected, files_name, nul_name, manifest_name, freeze_name])
    require(len(final_names) == 111 and len(set(final_names)) == 111, "final membership")
    for name in (files_name, nul_name, manifest_name, freeze_name):
        require(not (ROOT / name).exists(), "refuse overwrite")
    file_index = create(files_name, encode({"schema": "native_explicit_e7_portable_stage_supplement_files_v1", "files": selected}))
    nul_index = create(nul_name, b"".join(name.encode() + b"\0" for name in final_names))
    manifest = {
        "schema": "native_explicit_e7_portable_stage_supplement_manifest_v1",
        "paths_relative_to": "repository_root",
        "selection": {"author_exact_stage_paths": 87, "peer_payload_members": 12, "peer_manifest_freeze_terminal": 3, "root_review_correction_and_output_clarification": 3, "existing_files": 105, "existing_bytes": existing_bytes},
        "files": {files_name: file_index, nul_name: nul_index},
        "indexed_files": 107,
        "stage_files_including_manifest_and_freeze": 111,
        "scope": "Exact additive repository evidence stage list; earlier base packets remain separate.",
        "index_excludes_self_and_derived_metadata": [files_name, nul_name, manifest_name, freeze_name],
        "stage_list_includes_all_four_metadata_files": True,
        "all_selected_existing_bytes_checked_against_frozen_author_peer_and_root_records": True,
        "late_root_output_clarification_pinned_separately_from_prior_root_checked_files": True,
        "historical_failed_attempts_preserved": True,
        "git_operations_performed": False,
        "original_path_or_artifact_access": False,
        "execution_authorization": False,
        "proof_acceptance": False,
        "runtime_acceptance": False,
        "full_port_complete": False,
    }
    manifest_row = create(manifest_name, encode(manifest))
    freeze_row = create(freeze_name, encode({
        "schema": "native_explicit_e7_portable_stage_supplement_freeze_v1",
        "manifest": {"path": manifest_name, **manifest_row},
        "stage_paths": {"path": nul_name, **nul_index},
        "source_only": True,
        "execution_authorization": False,
        "proof_acceptance": False,
        "full_port_complete": False,
    }))
    for name, row in selected.items():
        checked(name, row)
    for name, row in ((files_name, file_index), (nul_name, nul_index), (manifest_name, manifest_row), (freeze_name, freeze_row)):
        checked(name, row)
    require(data(nul_name).split(b"\0")[:-1] == [n.encode() for n in final_names], "final list mismatch")
    print(json.dumps({"selected_existing_files": 105, "stage_files": 111, "indexed_files": 107, "files": file_index, "stage_paths": nul_index, "manifest": manifest_row, "freeze": freeze_row, "git_operations_performed": False, "full_port_complete": False}, sort_keys=True))


if __name__ == "__main__":
    main()
