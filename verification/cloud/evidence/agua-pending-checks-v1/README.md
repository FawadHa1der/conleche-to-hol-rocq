# Installation limit and per-item pending checks

The [provisional plan](plan.json) includes 1,584 modules and 20,391
project imports. Both targets are new. Recheck the full list with coqdep
and build in a new directory. The [previous plan](../agua-pending-dispatch-v1/README.md)
is preserved at `40c4a2fe0`. This plan supersedes it before execution.
Four source files changed and six modules entered the closure. These
records describe source work only. `full_port_complete=false`.

## Relation to the pinned source

The reference revision for the links below is
`25e131275d8e9df910c725eb770326f10a25a04e`.

* [DeclBase.lean](https://github.com/leanprover/con-agua/blob/25e131275d8e9df910c725eb770326f10a25a04e/ConAgua/Arena/DeclBase.lean#L31-L48)
  gives the inclusive 2^62 upper bound in PendR. Strengthen the old
  high-bit condition to that bound, retaining the exact write guard.
* [AguaLInstallationCount](../../../../rocq/AguaLInstallationCount.v)
  checks the call closure that excludes writes to array 67. Thus
  `intern_all_pins` leaves the limit read by the actual installation
  fold unchanged. The traversal statement is indexed by the count in
  the supplied prepared state. Joining that state to the source parser
  still needs the preparation proof.
* [AguaLPendingRange](../../../../rocq/AguaLPendingRange.v) follows
  the original mutually recursive functions from index zero, including
  an empty range. [AguaLPendingItem](../../../../rocq/AguaLPendingItem.v)
  follows the body through scratch entry, two loads, the call and
  scratch exit. Each index must be below 2^62 before multiplication.
* [PhaseBT.lean](https://github.com/leanprover/con-agua/blob/25e131275d8e9df910c725eb770326f10a25a04e/ConAgua/Arena/PhaseBT.lean#L421-L436)
  identifies the value-group handle at offset zero and visibility at
  offset two. [AguaLPendingReads](../../../../rocq/AguaLPendingReads.v)
  checks array 137 across the recursive calls, including scratch entry.
  It retains the exact arguments to `check_value_group` in visibility,
  group order and the array of the first phase.
* [AguaLPendingChecks](../../../../rocq/AguaLPendingChecks.v) joins
  each index and its actual heap to the loaded-image verdict, retaining
  the final memory relation on success.

The indexed pending records, their declaration positions, the semantics
of `check_value_group`, and the correspondence from the typed installation
fold remain open. This plan makes no claim that reading the right words
establishes their semantic interpretation.

## Reuse

Use the same source roots as the [initial ELF build](../agua-loaded-elf-driver-v4/README.md)
and profile `agua` in compile-only mode. Include the ELF build, the
reset guards, the anonymous-name run and the push/writer repair as
possible origins. A [read-only check](writer-origin.log) found all
879 compiler results in the latter against the current switch.
The ordinary incremental checks still apply for every selected object.
A larger combined audit needs to cover the ELF dependencies as well.
