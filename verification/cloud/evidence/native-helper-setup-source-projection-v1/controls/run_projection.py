"""Execute exactly the retained, pinned source-projection driver buffer."""
import sys
sys.dont_write_bytecode = True
import hashlib
import json
from pathlib import Path

SOURCE = Path("/workspace/conleche-to-hol-rocq/verification/cloud/evidence/native-helper-setup-source-projection-v1/controls/project_native_helper_setups_v1.py")
EXPECTED = "aaaed6197bcb6222d84876ca920b6548fa70aeaa6fa103ccb944ff213f3fc3e3"
raw = SOURCE.read_bytes()
if hashlib.sha256(raw).hexdigest() != EXPECTED:
    raise RuntimeError("frozen retained projection source changed")
ns = {"__name__": "retained_source_projection", "__file__": str(SOURCE)}
exec(compile(raw, str(SOURCE), "exec"), ns)
report = ns["run"](raw)
json.dump(report, sys.stdout, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
sys.stdout.write("\n")
raise SystemExit(0 if report["source_projection_complete"] else 1)
