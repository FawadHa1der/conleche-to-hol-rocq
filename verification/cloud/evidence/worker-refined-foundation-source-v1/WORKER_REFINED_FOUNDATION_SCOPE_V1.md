# Refined worker foundation: source-only scope

This package implements the first small foundation of
`WORKER_REFINED_MACHINE_DESIGN_V2.md`; it does not implement or prove the full
machine described there. Both new modules remain uncompiled and unaccepted.
The prior 1722/1723/1724 and 628 source packages are unchanged.

`SourceParallelHeldEntryRuntime` defines an explicit extended runtime
transition that installs the held deferred-count residual in the same common
runtime. Its guard checks a retained false stop reply, returned queue local,
held mutex and absence of a transaction. Existing caller primitives embed
unchanged. Source-PC selection and freshness are not inferred from this
runtime guard alone. Proven source statements establish the exact selected
and other queue locals, unchanged shared state and outer fields, unchanged
publication-record/pending-call projection, and the held-read invariant from
the existing `E.Locked` precondition. The extended runtime preserves the
existing pending-record invariant. It does **not** assert ordinary full queue
protocol throughout the exceptional reader phase.

`SourceParallelWorkerRefinedFoundation` has one authoritative refined task
table. `legacy_view` is computed; no second mutable task table is stored.
Legacy tasks embed with pointwise view agreement, avoiding any functional
extensionality assumption. The new control carries exact origin, statistics
and `lo hi`, alongside lock/locked-stop/held-read/sleep/unlock phases.

Its sixteen source-selected first-path rules are:

1. Old saturated wait boundary to refined lock request.
2. Actual mutex request from a returned queue local.
3. Actual successful acquisition to locked stop begin.
4. Fresh locked stop invocation.
5. Actual actor-labelled stop tick, requiring a pending stop task and Get fit.
6. Retained true locked-stop reply selects unlock.
7. Retained false with exact held-entry resources installs the held read,
   through the explicit extended runtime rule.
8. Nonpending held-reader local primitive, using one existing `L.Step`.
9. Pending read resumption from its exact queue local and retained reply.
10. Actor-labelled shared deferred-count tick and actual observer update.
11. Zero retained count executes actual wait/release-to-sleep.
12. Nonzero retained count selects unlock.
13. Actual unlock rejoins **refined legacy StopBegin**, retaining source args.
14. Conditional actual reacquisition selects unlock.
15. Fresh recurrent stop invocation at that real refined StopBegin.
16. The newly retained recurrent reply selects legacy Returning/PopBoundary.

There is no generic old-worker, foreign-runtime, completed-call, endpoint-
equivalence or notifier callback. The conditional reacquire rule does not
establish a reachable wake path: notification providers are absent. Actor-zero
clock/spawn rules, pop/cursor/per-record counter/install operations, and
source-authorized notifier composition remain to be integrated. No complete
`nextReady` or old `W.Runs` execution is claimed.

The first source-level invariant facts derive `E.Locked` from actual acquire,
preserve it across concrete stop-reference setters, and construct a correctly
selected held-read entry with `L.Invariant`. Get fit follows invocation and
is preserved by the actor's tick. Task updates retain other refined task
entries, origin ledger, drain and main fields. An explicit theorem identifies
the new unlock target as genuine refined `Legacy(W.StopBegin ...)`; it does
not say the unlock was an old `W.Step` out of WaitBoundary.

`extended_or_local` and `extended_history` project the sixteen-rule machine
to **SourceParallelHeldEntryRuntime**, with ordinary local control stutters
erased. Held entry uses the new `held_entry` constructor and is never treated
as an old `C.Step` or caller stutter. Reader body, reference and mutex primitives
use their existing concrete caller operations. This projection does not close
the old seven-target Entry/Runs-to-C.Step gap recorded in
`WORKER_HELD_ENTRY_PHYSICAL_SCOPE_AUDIT_V1.md`; it supplies a separately named,
explicit operational target for this new foundation only.

Still open are the design's all-actor invariant and global mixed-step
preservation, reachable source-PC/local correspondence, freshness through
full histories, exact foreign-holder scheduling, protected count coherence
under every permitted foreign step, cursor/record/installation integration,
notification synchronization for all affected waiters, and complete source
control composition. In particular `CountPending`'s legacy `PopRunning` case
is a coarse outer authorization for the existing actual count-tick operation;
the stronger relation to its pending queue local must be derived by the future
global invariant. `W.CountWaiting` is not classified as a shared count owner.
No root claim of global preservation follows from the local entry frames.

No fairness, native task/address identity, native condition-variable behavior,
termination, final worker return, full port, or final audit is established.
All readiness, proof acceptance and completion flags remain false until the
required independent reviews and actual proof checks for their precise scope.
