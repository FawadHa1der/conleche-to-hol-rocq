# Worker control histories for the selected report failure

The [control projection](../../../../rocq/SourceParallelWorkerControlProjection.v)
records events from adjacent worker program counters. It projects
the original scheduler, refined lock acquisition and exceptional
shutdown, including wakeups. The [joined history](../../../../rocq/SourceParallelSelectedHistory.v)
ties the two workers to the same schedule and registered origins,
through the delayed installation, final search round and both stored
replies. The expected packet uses the final promise array from the
[previous selection](../main-stop-selected-v3/README.md).

The [plan](delta.json) retains all 1,785 earlier module records.
The 39 targets select 1,787 modules and 21,312 direct imports. Use
this plan for a single compiler pass over the related changes.

From the repository root, reconstruct the provisional inputs in a fresh directory.

```sh
cd verification/cloud
python3 -B rocq_plan_delta.py unpack evidence/main-stop-selected-v2/plan.json evidence/main-stop-selected-v4/inputs evidence/main-stop-selected-v4/delta.json
```

This schedule still assumes a single declaration, two workers, positive
parts, no marks and a first heartbeat failure. It projects the earlier
interleaving to worker control traces. It does not assert an uninterrupted
task-store round during cleanup. Full scheduler refinement, native task
identity and arbitrary interleavings remain open. These two drafts
have had only static checks. Compilation and kernel checking are pending.
`full_port_complete=false`.
