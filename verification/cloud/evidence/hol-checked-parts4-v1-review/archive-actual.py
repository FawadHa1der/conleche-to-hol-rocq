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
BUILD = PROOF / "hol-linux-checked-parts4-v1"
ATTEMPTS = PROOF / "hol-linux-checked-parts4-evidence-v1"
ARCHIVE = EVIDENCE / "hol-checked-parts4-v1-actual.tar.gz"
MANIFEST = EVIDENCE / "hol-checked-parts4-v1-actual-archive.json"


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


assert digest(BUILD / "checked_parts4-result.json") == "9440745dedc549d6c48791f71d4bf20732819e299ae91b6933ae151885477e47"
assert digest(BUILD / "checked_parts4-ledger.json") == "9f207d2a7e19e05929d0554216eb75247306d07be7b21044dd7cb910bc73afc0"
review = EVIDENCE / "hol-checked-parts4-v1-review/actual-checked-parts4-review.json"
assert digest(review) == "5a36b736033c7bdc6fd8e874870ba9fd566952f90a11979314e3948633edbadb"
result = json.loads((BUILD / "checked_parts4-result.json").read_text())
assert result["status"] == "fresh_checked_parts4_exact9_exports_and_state_extension_passed"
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
    CLOUD / "review_hol_checked_parts4.py", CLOUD / "test_review_hol_checked_parts4.py",
    CLOUD / "test_hol_checked_parts4_v2.py", CLOUD / "checked-parts4-linux-plan-v2.json",
    CLOUD / "hol-checked-parts4-validator-independent-source-review-v1.json",
    EVIDENCE / "checked-parts4-validator-root-review-v1/review.json",
    EVIDENCE / "checked-parts4-bound-root-review-v2/review.json", review, Path(__file__),
]
for path in extras:
    files["reviewed-controls/" + str(path.relative_to(CLOUD))] = path
outer = PROOF / "cloud-bootstrap/hol-checked-parts4-v2.log"
files["cloud-bootstrap/hol-checked-parts4-v2.log"] = outer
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
    "status": "Actual10commands_and_strict9export_state_receipt_audit_passed_complete_archive_readback_verified",
    "archive": ARCHIVE.name, "archive_sha256": digest(ARCHIVE), "archive_bytes": ARCHIVE.stat().st_size,
    "file_count": len(index), "full_readback_verified": True, "live_files_unchanged_after_archive": True,
    "result_sha256": digest(BUILD / "checked_parts4-result.json"),
    "ledger_sha256": digest(BUILD / "checked_parts4-ledger.json"), "strict_review_sha256": digest(review),
    "fresh_mathematical_prefix_only": 210, "historical_registry_identity_claimed": False,
    "full_port_complete": False, "port_proof_acceptance": False,
    "files": index,
}
with MANIFEST.open("x") as stream:
    json.dump(manifest, stream, indent=2)
    stream.write("\n")
print(json.dumps({key: manifest[key] for key in ("status", "archive_sha256", "archive_bytes", "file_count")}))
print(json.dumps({"manifest_sha256": digest(MANIFEST)}))
