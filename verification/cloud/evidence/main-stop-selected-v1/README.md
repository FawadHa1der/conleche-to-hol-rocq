# Worker selected before the first heartbeat fails

The [joint plan](plan.json) adds five modules to the
[drain plan](../main-stop-drain-v2/README.md) with the same hashes and
dependencies for all 1,776 earlier modules. It covers 39 targets in
1,781 modules with 21,099 direct imports. Run the combined compiler plan
to check the race repairs, joins and this schedule together.

The new schedule has one declaration, two workers, positive parts and
marks disabled. Actor 1 claims the cursor before the fault. Actor 2
reaches its wait. Main stops the workers and resolves the promise during
cleanup. Actor 1 then resumes with an ignored resolution, publishes the
result, signals and returns without a further dependency. The release
proof uses the earlier-index bound to derive the empty successor list.

[The proposed theorem](../../../../rocq/SourceParallelSelectedRelease.v)
connects the stopped state to a controlled install body and runtime trace.
It leaves general interleavings, a full drain after this selected race,
native task identity and the external process result open. Source and
dependency checks only. Compilation and kernel review are pending.
`full_port_complete=false`.
