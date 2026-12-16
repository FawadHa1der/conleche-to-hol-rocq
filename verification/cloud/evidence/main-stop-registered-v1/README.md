# Worker registration and drain for arbitrary handle counts

The [draft](../../../../rocq/SourceParallelWorkerRegisteredHistory.v)
generalizes the [selected history](../main-stop-selected-v4/README.md).
The registration proof derives the ordered handles, coverage of
every handle, actual drain swap and read, registered origins and
the worker control histories across the claim, refined and shutdown
schedules. Main must preserve the caller and stop reference.

The drain proof allows a mix of workers at Loop None and Returning.
It uses a final read round for the former and retains each worker's
own timing and cursors through publication and wait. It depends on
cleanup and the specified final program counters. Workers still in
the installer must reach those boundaries. General progress and
native task identity are open.

The [plan](delta.json) keeps all 1,787 entries of the previous
selection. Its 40 targets cover 1,788 modules and 21,344 direct
imports. The new root selects 1,755 of those modules. From this
directory prepare the provisional inputs with

```sh
python3 -B ../../rocq_plan_delta.py unpack ../main-stop-selected-v2/plan.json inputs delta.json
```

Reuse the [1,747 verified compiles](../main-stop-race-v2/README.md)
subject to the incremental driver's checks. Compile the 41 remaining
modules in one pass. Compilation and recursive checking are pending.
`full_port_complete=false`.
