# Joint selection through the worker memo proof and x64 string call

Keep the 108 targets from the [previous audit](../agua-worker-reader-audit-v1/README.md).
Add [AguaLPendingTempMemoOrdered](../agua-worker-copy-loop-v4/README.md)
and [X64DriverRomStringCall](../x64-rom-copy-loop-v9/README.md).
The [three live origins](origins.json) cover 7,117, 35 and 30 modules
in that order. The worker and reader alone share 1,410 modules.
The 110 targets together require 7,182 unique modules and 97,968
direct imports. This is a compiler selection only.

The [independent planner comparison](compare.py) recomputed both
the plan and source pins from a full parse. They matched byte for
byte. The [measurement](comparison.json) was 9.2898 seconds for
the full parse and 0.8463 seconds with 65 sources reparsed. Both
hash the entire closure. The earlier [unrestricted forecast](forecast.json)
was followed by the [pinned profile forecast](profile-forecast.json)
after recovery of duplicate disk space. The latter checked 91,496
files with no pending compiles. All [106 tests](tests.log) passed.

From the repository root, recreate the source inputs in a fresh
directory. After confirming that the serial proof lock is free and
the live limits allow the run, use the monitored execution below.
Save the actual launch and terminal tool responses in this directory.
Keep the full recursive check, both coqdep reports and the independent
review of the resulting evidence.

```sh
e=verification/cloud/evidence
d="$e/agua-worker-copy-selection-v1"
python3 -B verification/cloud/rocq_plan_delta.py unpack \
  "$e/agua-elf-request-rows-v1/plan.json" "$d/inputs" "$d/delta.json" \
  --via "$e/agua-output-report-v1/delta.json"
exec /opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12 -B -u verification/cloud/driver_exit.py verification/cloud/rocq_incremental.py \
  --plan verification/cloud/evidence/agua-worker-copy-selection-v1/inputs/plan.json \
  --source-pins verification/cloud/evidence/agua-worker-copy-selection-v1/inputs/pins.json \
  --prefix /workspace/.proof-native/opam/conleche-linux \
  --profile agua-worker-copy \
  --source-root /workspace/.proof-native/linux-generated \
  --source-root /workspace/.proof-native/checker-byte-groups-v1 \
  --source-root /workspace/.proof-native/checker-link-segments-v3 \
  --origin /workspace/.proof-native/agua-worker-reader-audit-v1 \
  --origin /workspace/.proof-native/agua-worker-copy-loop-v4 \
  --origin /workspace/.proof-native/x64-rom-copy-loop-v9 \
  --build /workspace/.proof-native/agua-worker-copy-selection-v1
```

The worker still requires the starting invariants, lookup and
substitution reads. The x64 matching branch rests on ReaderInputs,
the base bounds, loaded text and separation. It reaches the callee
entry. Its body and general execution correspondence remain open.

`recursive_kernel_checked=false`, `proof_acceptance=false`,
`full_port_complete=false`.

## Evidence review

The [source check](check-origins.log) verifies that the union of the
three saved plans has the pinned target order and dependency graph.
Run [check_audit.py](check_audit.py) with the interpreter above and
`--origins` for that check, `--start` after kernel admission or
`--finish` once the driver has exited. The last mode first checks
the live request, every marker, dependency and object, and the
original wait status. It then calls the [receipt inspector](closed_run.py).

A [regression test](test_closed_run.py) exercised the inspector
on the earlier 7,117-library audit. The [first test](receipt-test.log)
exposed a missing terminal-response reader. After the fix, the
[retest](receipt-retest.log) verified all six command receipts,
61,515 resource samples and the four empty categories. It also
rejected a substituted wait status. These results apply only to
the historical build. The 65 additional modules still need coqchk.
