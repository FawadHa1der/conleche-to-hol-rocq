# Error location and live promotion in the pending queue

The [new source plan](plan.json) includes all 1,337 entries of the
[error class plan](../agua-elf-abort-classes-v1/README.md) and all
1,984 names of the [earlier queue plan](../agua-pending-promoted-v2/README.md).
Its only changed prior source is the strengthened
[AguaLPendingPromoted](../../../../rocq/AguaLPendingPromoted.v).
It has seven targets, 1,998 modules and 23,935 imports. These are
proposed theorems pending compilation and recursive checking.

## When the checker reports an error

The pinned [check_b entry](https://github.com/leanprover/con-agua/blob/25e131275d8e9df910c725eb770326f10a25a04e/ConAgua/Checker/Entry.lean#L130-L145)
uses the copied header and the pending count from phase A. The
[original loop](https://github.com/leanprover/con-agua/blob/25e131275d8e9df910c725eb770326f10a25a04e/ConAgua/Arena/CheckerL.lean#L104-L135)
calls the item checker before recurring.

* [AguaLPendingAbortRange](../../../../rocq/AguaLPendingAbortRange.v)
  records the exact index and remaining fuel of the failing item.
  The earlier successful calls form an ordered trace with the heap
  at failure as its endpoint. The loop's own capacity guard aborts
  with zero.
* [AguaLPendingAbortItem](../../../../rocq/AguaLPendingAbortItem.v)
  uses the no-verdict property of both scratch calls. Neither a
  bounds error nor a scratch failure can explain a nonzero tag.
  The remaining site calls `check_value_group` with visibility and
  group pointer from the same heap, in that order.
* [AguaLPendingFailure](../../../../rocq/AguaLPendingFailure.v)
  distinguishes a tagged phase A abort from this phase B trace.
  The [ELF endpoint](../../../../rocq/AguaLELFVerdict.v) uses one
  execution for the successful checks, error implications, registers,
  memory and caller return. Exhaustion and class-zero outcomes remain
  possible. The pointer's high-level meaning and the matching ConRon
  error are open.

## What survives promotion

In [the promotion program](https://github.com/leanprover/con-agua/blob/25e131275d8e9df910c725eb770326f10a25a04e/ConAgua/Arena/PromoteProg.lean#L74-L108)
a successful `promote_new` can allocate and write many records.
The proof fixes the existing live prefix of the EREC word array
at entry. [Keep](../../../../rocq/AguaLEnvPromoteKeep.v) and
[Stores](../../../../rocq/AguaLEnvPromoteStores.v) track that prefix
through allocation, copy and individual writes. [Flow](../../../../rocq/AguaLEnvPromoteFlow.v)
checks recursive calls and arities. [Rules](../../../../rocq/AguaLEnvPromoteRules.v)
and [Records](../../../../rocq/AguaLEnvPromoteRecords.v) handle rule
lists, group headers and constant records. The [combined argument](../../../../rocq/AguaLEnvPromoteNew.v)
takes the existing pool bound and the actual successful call.
The strengthened `some_promoted` aims to derive the prefix extension
previously assumed after that call. The incoming queue relation, input
decode, pool size and promoted handle bounds remain explicit.

## Next compile

Run with the same generated roots as the [ELF build](../agua-loaded-elf-driver-v4/README.md)
and the incremental `agua` compile-only profile. The current ELF v6,
reset guards v12, anonymous v1 and push/writer v4 origins have 1,736
matching source and import entries in total. The runner must check
the actual objects and receipts before reuse. If the four-module
error class extension has compiled, include that origin first.
This replaces the proposed pending v2 run. The broader 5,172-module
installation plan is independent.

`full_port_complete=false`.
