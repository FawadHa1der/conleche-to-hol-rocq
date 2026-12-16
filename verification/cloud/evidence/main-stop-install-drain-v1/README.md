# Finish controlled installers before waiting for stored tasks

[The draft](../../../../rocq/SourceParallelWorkerInstallDrain.v)
extends the [registered history](../main-stop-registered-v1/README.md).
For a matching shutdown with idle live actors, the worker can be at
the installation boundary, the loop with no key or the return point.
Caller-side installer executions must have valid ownership, use
`noMark=true` and end with no retained key. They may be scheduled in
any permutation of the registered lanes. Main waits in handle order.

The general statement constructs the live calls and timing from
those executions. It extends the control traces and carries the
same runtime through cleanup and the stored waits. The two-worker
heartbeat example specializes the result to an initialized schedule
with one declaration and positive parts, including an interrupted
installer whose promise was resolved during cleanup.

General construction of installer executions, retained keys,
marking, other interrupted states, progress and native correspondence
remain open. Both new statements still need compilation and audit.

All 1,788 prior entries are unchanged. The 41 roots of the
[combined selection](delta.json) cover 1,789 modules and 21,402
imports. The new root has 1,768 modules and 20,790 imports.
Materialize the plan in this directory with

```sh
python3 -B ../../rocq_plan_delta.py unpack ../main-stop-selected-v2/plan.json inputs delta.json
```

Compile the 42 extensions together, subject to origin checks on the
[1,747 previous compiles](../main-stop-race-v2/README.md).
`full_port_complete=false`.

## Compilation stopped at the memory limit

The [driver](driver.log) reused 1,739 compiles and added 15 through
SourceParallelWorkerControlProjection. During the next compile,
SourceParallelWorkerRegisteredHistory reached 12,891,258,880 bytes
of sampled process group RSS. The 12 GiB guard stopped the command
after 94.85 seconds. There is no success marker for this module.
The [diagnostic](diagnostics.json) and [terminal return](terminal-tool-return.json)
preserve the failure. The [origin review](check-origins.log)
verified 1,754 successful compiles across 19,827 files.

The [build archive](build.tar.gz) excludes object files. The
[compiler archive](new-compiler-outputs.tar.gz) preserves the
15 new objects. Verify both sidecars from the repository root.
With the archived build in its original location and the sources
at this revision, repeat the stopped command review from here with

```sh
python3 -B review.py /workspace/.proof-native/main-stop-install-drain-v1 | cmp - diagnostics.json
```

Eight previously successful modules from the race selection occur
after the stop. The next attempt can check both origins for reuse.
No new recursive verification is claimed.

## Recovery after the stop

The [trial](restore-trial.log) reconstructed the 1,754 successes
and 1,747 race successes with 1,739 common compiles. All 1,762
distinct modules remain available through two origins. Each earlier
selection is covered by identical source, object, dependency and
compiler receipt hashes. Recovery verifies those matches and copies
only the data required by the two origins and their original receipts.
The new trial used 3,917 copies and checked 21,747 files. The previous
[race trial](../main-stop-race-v2/restore-trial.log) needed 8,949
copies to expose all five historical selections individually.

From the repository root, repeat the temporary trial with

```sh
python3 -B verification/cloud/restore_rocq_origins.py main --continuation
(cd verification/cloud && python3 -B -m unittest test_restore_rocq_origins)
```

All 45 tests passed, including rejection of wrong stop locations,
exit codes, memory limits, unrecorded stops and false coverage.
The trial leaves installed builds untouched. After an actual restore,
use the printed origin check before compilation.
