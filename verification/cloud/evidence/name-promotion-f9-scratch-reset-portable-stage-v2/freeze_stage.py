"""Seal the exact reviewed F9 repository evidence union; no Git operations."""
from pathlib import Path, PurePosixPath
import hashlib
import json

ROOT = Path(__file__).absolute().parents[4]
BASE = "verification/cloud/evidence/name-promotion-f9-scratch-reset-portable-stage-v2"
PEER = "verification/cloud/evidence/name-promotion-f9-scratch-reset-execution-independent-v1"
AUTHOR = "verification/cloud/evidence/name-promotion-f9-scratch-reset-source-v1"
ROOT_REVIEW = "verification/cloud/name-promotion-f9-scratch-reset-execution-root-source-review-v1.json"
PEER_TERMINAL = "verification/cloud/evidence/name-promotion-f9-scratch-reset-execution-independent-freeze-collection-v1.json"
AUTHOR_TERMINAL = "verification/cloud/evidence/name-promotion-f9-scratch-reset-execution-source-terminal-v1.json"
AUTHORITY = {
    PEER + "/manifest.json": "301c6f7e41cd50bba71ae2834244d14ef18f99ec6693b9524b8a4824ef82df74",
    PEER + "/freeze.json": "9383b55ea8002dcd2fb2f3f5668fa223ae44ece80b2e47b9680477c550df6ad8",
    AUTHOR + "/manifest.json": "2f105b3f7973e580ea947f95e9ba40c28f4e62acb13f7605ae341d031fbf252e",
    AUTHOR + "/freeze.json": "6e525468b6a960b6682c00ebe192fcc1a6d28563d16b2162b0a1b968486370a2",
    AUTHOR_TERMINAL: "b73c4be94a3f5f546492092cf02e180b4725c6092da83de2b10dfbdcf5703ef6",
    PEER_TERMINAL: "1544cf10997f861cffb3338898d531147ca5fbb22ec8fa1f9f6ae78338bb1b01",
    ROOT_REVIEW: "06c96503dd55a2074038cf4383115c43d846cf43a3c2fdef047e464979bdd237",
}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def descriptor(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}


def read(name):
    p = PurePosixPath(name)
    check(not p.is_absolute() and str(p) == name and ".." not in p.parts, "unsafe path")
    check(p.parts[0] in ("rocq", "verification"), "outside source evidence")
    check("\n" not in name and "\0" not in name, "unsafe separator")
    cursor = ROOT
    for part in p.parts:
        cursor = cursor / part
        check(not cursor.is_symlink(), "symlink refused")
    return cursor.read_bytes()


def encode(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()


def create(name, raw):
    with (ROOT / name).open("xb") as stream:
        stream.write(raw)
    return descriptor(raw)


def main():
    auth = {}
    for name, sha in AUTHORITY.items():
        auth[name] = descriptor(read(name))
        check(auth[name]["sha256"] == sha, "authority hash mismatch")
    peer = json.loads(read(PEER + "/manifest.json"))
    check(all(set(row) == {"path", "bytes", "sha256"} and row["path"] == name for name, row in peer["files"].items()), "peer row schema")
    files = {name: {"bytes": row["bytes"], "sha256": row["sha256"]} for name, row in peer["files"].items()}
    check(len(files) == 136, "peer exact membership count")
    author = json.loads(read(AUTHOR + "/manifest.json"))
    check(len(author["files"]) == 17, "author membership count")
    for name, row in author["files"].items():
        check(files.get(name) == row, "author member missing or changed in reviewed union")
    for name, row in auth.items():
        check(name not in files or files[name] == row, "conflicting authority row")
        files[name] = row
    check(len(files) == 140, "exact existing union size")
    root = json.loads(read(ROOT_REVIEW))
    check(root["source_review_passed"] is True, "root source review missing")
    check(root["execution_authorization"] is False and root["proof_acceptance"] is False and root["full_port_complete"] is False, "unexpected actual scope")
    for name, row in files.items():
        check(descriptor(read(name)) == row, "selected file changed: " + name)
        historical = str(ROOT / name)
        if historical in root["checked_files"]:
            check(root["checked_files"][historical] == row["sha256"], "root reviewed pin mismatch")
    for name in ('verification/cloud/evidence/name-promotion-f9-scratch-reset-portable-stage-v1/freeze_stage.py', 'verification/cloud/evidence/name-promotion-f9-scratch-reset-portable-stage-v1/failure-preservation.json'):
        files[name] = descriptor(read(name))
    files[BASE + "/freeze_stage.py"] = descriptor(read(BASE + "/freeze_stage.py"))
    files = dict(sorted(files.items()))
    own = [BASE + suffix for suffix in ("/files.json", "/stage-paths.nul", "/manifest.json", "/freeze.json")]
    paths = sorted([*files, *own])
    check(len(files) == 143 and len(paths) == len(set(paths)) == 147, "final exact membership")
    index = create(own[0], encode({"schema": "f9_reset_execution_portable_files_v2", "files": files}))
    nul = create(own[1], b"".join(n.encode() + b"\0" for n in paths))
    flags = {"source_only": True, "git_operations_performed": False, "execution_authorization": False, "compiler_or_kernel_executed": False, "proof_acceptance": False, "full_port_complete": False}
    manifest = create(own[2], encode({"schema": "f9_reset_execution_portable_manifest_v2", "paths_relative_to": "repository_root", "existing_reviewed_files": 140, "peer_exact_members": 136, "author_exact_members_included": 17, "all_seven_Rocq_modules_and_three_first_drafts_included": True, "all_author_peer_root_terminal_and_anchor_correction_evidence_included": True, "preserved_failure_files": 2, "indexed_files": 143, "stage_file_count": 147, "files": {own[0]: index, own[1]: nul}, "index_excludes_derived_metadata": own, **flags}))
    freeze = create(own[3], encode({"schema": "f9_reset_execution_portable_freeze_v2", "manifest": {"path": own[2], **manifest}, "stage_paths": {"path": own[1], **nul}, **flags}))
    for name, row in files.items():
        check(descriptor(read(name)) == row, "final source hash mismatch")
    for name, row in zip(own, (index, nul, manifest, freeze)):
        check(descriptor(read(name)) == row, "final metadata hash mismatch")
    print(json.dumps({"existing_files": 142, "stage_files": 147, "files": index, "stage_paths": nul, "manifest": manifest, "freeze": freeze, "git_operations_performed": False, "full_port_complete": False}, sort_keys=True))


if __name__ == "__main__":
    main()
