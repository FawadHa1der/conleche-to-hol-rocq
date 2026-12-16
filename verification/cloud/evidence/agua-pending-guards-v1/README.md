# Reduce the reachable theorem-guard obligations

[Selection](delta.json) uses the [print request base](../agua-elf-print-request-v1/plan.json).
It includes the 3,034 [core call](../agua-pending-core-calls-v1/README.md)
entries unchanged. Of the 155 additions, 149 are already in the
[linked plan](../agua-elf-linked-queue-v2/README.md). The plans agree
on shared sources and direct imports. This is a dependency check only.

The six additional drafts address different parts of the guard.

* [Open levels](../../../../rocq/AguaLPendingOpenLevel.v) and
  [level memoization](../../../../rocq/AguaLPendingLevelMemo.v) track
  simplification, resets and physical cache hit or comparison paths.
* [Calls](../../../../rocq/AguaLPendingGuardCalls.v) exposes the actual
  copy, variable checks, traversals and memo clears with intermediate
  heaps. [Soundness](../../../../rocq/AguaLPendingGuardSound.v) reduces
  a successful cache miss to a pinned zero and a possible counterexample
  when the scratch name tier is open. The closed case uses the existing
  comparison contract.
* [Slice](../../../../rocq/AguaLPendingGuardSlice.v) and
  [frame](../../../../rocq/AguaLPendingGuardFrame.v) relate the parameter
  copy to the source vector, allocator frontier and raw readbacks.

The proof obligations include an appropriate cache relation, the
open-scratch comparison case and simulations of four traversals.
No compilation or recursive audit is claimed. `full_port_complete=false`.
