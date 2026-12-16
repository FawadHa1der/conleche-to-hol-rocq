# Packet identity after cleanup, installation and drain

[The new proof draft](../../../../rocq/SourceParallelSelectedExact.v)
tracks the promise array across Main's cleanup. The active worker's
queries and the publication history survive resolution of the pending
promise. The resumed installer then finishes on this same history.
The final cell supplies an equality between the published packet
and the expected packet computed from the final array at index zero.

The proposed exact_drain uses the same witness as the [two replies
and Main exit](../main-stop-selected-v2/README.md). Its [plan](delta.json)
preserves all 1,784 previous records and adds one module. The 39
roots now select 1,785 modules with 21,265 direct imports.

From the repository root, reconstruct both files in a fresh directory.

```sh
cd verification/cloud
python3 -B rocq_plan_delta.py unpack evidence/main-stop-selected-v2/plan.json evidence/main-stop-selected-v3/inputs evidence/main-stop-selected-v3/delta.json
```

The schedule still has a single declaration, two workers, positive
parts, disabled marks and a first heartbeat failure. The task table
starts at the resumed loop. The earlier task history, arbitrary
interleavings and native behavior remain open. The source checks
give no compiler or recursive kernel credit. `full_port_complete=false`.
