#!/usr/bin/env python3
"""Pure static32 auditor checks; proof execution, locking and native reads denied."""
import contextlib
import fcntl
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

cloud = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(cloud))
def deny_native(event, args):
    if event == "open" and args and isinstance(args[0], (str, bytes)):
        name = args[0].decode() if isinstance(args[0], bytes) else args[0]
        if str(Path(name).absolute()).startswith("/workspace/.proof-native/"):
            raise AssertionError("actual native evidence read forbidden in source-only review")
sys.addaudithook(deny_native)
import linux_job

out = Path(__file__).parent
files = ["review_hol_static32_v3.py", "test_review_hol_static32_v3.py", "rebuild_hol_static32.py",
         "static32-linux-plan-v1.json", "static32_prestate.ml", "static32_ledger.ml",
         "test_hol_static32.py", "review_hol_checked_parts4.py", "hol_evidence.py", "linux_job.py"]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
before = {name: sha(cloud / name) for name in files}
with contextlib.ExitStack() as guards:
    for target, name in ((subprocess, "Popen"), (fcntl, "flock"), (linux_job, "run")):
        guards.enter_context(patch.object(target, name, side_effect=AssertionError("proof/native process or lock forbidden")))
    suite = unittest.defaultTestLoader.loadTestsFromNames(["test_review_hol_static32_v3", "test_hol_static32"])
    with (out / "tests.log").open("x") as stream:
        result = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
if before != {name: sha(cloud / name) for name in files}:
    raise AssertionError("frozen source changed during tests")
manifest = {"status": "pure_source_tests_passed" if result.wasSuccessful() else "failed",
            "test_count": result.testsRun, "failures": len(result.failures), "errors": len(result.errors),
            "source_sha256": before, "test_harness_sha256": sha(Path(__file__)),
            "tests_log_sha256": sha(out / "tests.log"), "proof_process_and_lock_forbidden": True,
            "actual_native_reads_forbidden": True, "actual_static32_run_or_acceptance": False, "preserved_rejected_v1": True, "preserved_rejected_v2": True,
            "full_port_complete": False,
            "scope": "New static32 completed-result auditor source/synthetic evidence only; no actual HOL proof acceptance."}
with (out / "manifest.json").open("x") as stream:
    json.dump(manifest, stream, indent=2)
    stream.write("\n")
print(json.dumps({k: manifest[k] for k in ("status", "test_count", "failures", "errors")}))
raise SystemExit(0 if result.wasSuccessful() else 1)
