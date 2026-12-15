# Following the fresh pointer through the pending append

This [plan](plan.json) includes all 1,974 modules of the
[record plan](../agua-pending-pool-v1/README.md) with unchanged pins and
imports. It adds seven source files plus three existing dependencies.
The combined plan covers 1,984 modules, 23,780 imports and seven targets.
Use this plan in place of the previous one for the first compilation.
It has not yet run. The existing 5,172-module installation plan is a
separate target and does not use the new promotion result yet.

## The argument order matters

In the pinned [CheckerL.lean](https://github.com/leanprover/con-agua/blob/25e131275d8e9df910c725eb770326f10a25a04e/ConAgua/Arena/CheckerL.lean#L46-L60)
the call to `promote_vg` receives the new visibility. The subsequent
`pend_push` receives the returned pointer, current installation index
and old visibility. The second promotion and scratch cleanup occur
after that append.

* [AguaLEnvPromoteFrame](../../../../rocq/AguaLEnvPromoteFrame.v)
  supplies the protection check for the 127 reachable functions of
  the four calls used for clearing, reading and promoting handles.
* [AguaLEnvPromoteSlice](../../../../rocq/AguaLEnvPromoteSlice.v) and
  [AguaLEnvPromoteCv](../../../../rocq/AguaLEnvPromoteCv.v) track
  the writes into the parameter slice and the other header fields.
* [AguaLEnvPromoteVg](../../../../rocq/AguaLEnvPromoteVg.v) follows
  the [six calls](https://github.com/leanprover/con-agua/blob/25e131275d8e9df910c725eb770326f10a25a04e/ConAgua/Arena/Promote.lean#L877-L889)
  through allocation and readback at the new pointer. The old group's
  kind and value enter through its successful initial decode.
* [AguaLPendingPromoted](../../../../rocq/AguaLPendingPromoted.v)
  connects that result to the queue, count and final heap using
  the actual `is_some` execution. The original queue relation, live
  source group and pool capacity are explicit hypotheses. The new
  decode still requires 32-bit bounds for the promoted name, type,
  level parameters and expression. The final queue relation also
  requires preservation of the live EREC prefix by `promote_new`.

Identifying the promoted handles with their source meanings, proving
the remaining premises throughout all installation branches and the
full traversal, and recursive checking remain open.
`full_port_complete=false`.
