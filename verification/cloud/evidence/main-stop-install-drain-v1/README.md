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
