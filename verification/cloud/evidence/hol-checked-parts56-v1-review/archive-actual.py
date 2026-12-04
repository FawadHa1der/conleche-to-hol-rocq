#!/usr/bin/env python3
"""Archive completed actual evidence and verify every member; no proof execution."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import tarfile

ROOT = Path(__file__).resolve().parents[4]
PROOF = Path("/workspace/.proof-native")
CLOUD = ROOT / "verification/cloud"
EVIDENCE = CLOUD / "evidence"
BUILD = PROOF / "hol-linux-checked-parts56-v1"
ATTEMPTS = PROOF / "hol-linux-checked-parts56-evidence-v1"
ARCHIVE = EVIDENCE / "hol-checked-parts56-v1-actual.tar.gz"
MANIFEST = EVIDENCE / "hol-checked-parts56-v1-actual-archive.json"


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


assert digest(BUILD / "checked_parts56-result.json") == "b55eeb5fc2feee38d27f3228c5a07fb561c489d60ad82556aaa4958a6fa332c5"
assert digest(BUILD / "checked_parts56-ledger.json") == "1ebc5c6443ce5e47ecd06019677807f7ee23ff5084a8c7cf1226babee54e4afb"
review = EVIDENCE / "hol-checked-parts56-v1-review/actual-checked-parts56-review.json"
assert digest(review) == "ddae3a8a45a67c3e823ca7aaf8dd99272aa5e45625394c7e93115f4bdf3cb5bd"
result = json.loads((BUILD / "checked_parts56-result.json").read_text())
assert result["status"] == "fresh_checked_parts56_exact250_exports_and_state_extension_passed"
files = {}
for tree in (BUILD, ATTEMPTS):
    for path in sorted(tree.rglob("*")):
        assert not path.is_symlink(), ("unexpected symlink", path)
        if path.is_file():
            files[str(path.relative_to(PROOF))] = path
for name, expected in result["inputs"].items():
    path = Path(name)
    if path.is_relative_to(CLOUD):
        assert digest(path) == expected, ("changed reviewed input", path)
        files["reviewed-controls/" + str(path.relative_to(CLOUD))] = path
extras = [
    CLOUD / "review_hol_checked_parts56.py", CLOUD / "test_review_hol_checked_parts56.py",
    CLOUD / "test_hol_checked_parts56.py", CLOUD / "checked-parts56-linux-plan-v1.json",
    CLOUD / "hol-checked-parts56-validator-independent-source-review-v1.md",
    EVIDENCE / "checked-parts56-validator-independent-source-v1/review.json",
    EVIDENCE / "checked-parts56-validator-root-review-v1/review.json", review, Path(__file__),
]
for path in extras:
    files["reviewed-controls/" + str(path.relative_to(CLOUD))] = path
outer = PROOF / "cloud-bootstrap/hol-checked-parts56-v1.log"
files["cloud-bootstrap/hol-checked-parts56-v1.log"] = outer
index = {name: {"sha256": digest(path), "size": path.stat().st_size} for name, path in sorted(files.items())}
with ARCHIVE.open("xb") as stream:
    with tarfile.open(fileobj=stream, mode="w:gz", compresslevel=1) as archive:
        for name, path in sorted(files.items()):
            archive.add(path, arcname=name, recursive=False)
seen = set()
with tarfile.open(ARCHIVE, "r:gz") as archive:
    for member in archive:
        assert member.isfile() and member.name in index and member.name not in seen
        h = hashlib.sha256()
        stream = archive.extractfile(member)
        assert stream is not None
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
        assert h.hexdigest() == index[member.name]["sha256"]
        assert member.size == index[member.name]["size"]
        seen.add(member.name)
assert seen == set(index)
assert all(digest(path) == index[name]["sha256"] and path.stat().st_size == index[name]["size"] for name, path in files.items())
manifest = {
    "recorded_utc": datetime.now(timezone.utc).isoformat(),
    "status": "Actual62commands_and_strict250export_state_receipt_audit_passed_complete_archive_readback_verified",
    "archive": ARCHIVE.name, "archive_sha256": digest(ARCHIVE), "archive_bytes": ARCHIVE.stat().st_size,
    "file_count": len(index), "full_readback_verified": True, "live_files_unchanged_after_archive": True,
    "result_sha256": digest(BUILD / "checked_parts56-result.json"),
    "ledger_sha256": digest(BUILD / "checked_parts56-ledger.json"), "strict_review_sha256": digest(review),
    "fresh_mathematical_prefix_only": 206, "historical_registry_identity_claimed": False,
    "full_port_complete": False, "port_proof_acceptance": False,
    "files": index,
}
with MANIFEST.open("x") as stream:
    json.dump(manifest, stream, indent=2)
    stream.write("\n")
print(json.dumps({key: manifest[key] for key in ("status", "archive_sha256", "archive_bytes", "file_count")}))
print(json.dumps({"manifest_sha256": digest(MANIFEST)}))
