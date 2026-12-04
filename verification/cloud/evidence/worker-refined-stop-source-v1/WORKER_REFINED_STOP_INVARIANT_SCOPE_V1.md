# Refined stop-reference invariant: source-only scope

`SourceParallelRefinedStopInvariant.v` adds one concrete slice of the proposed
all-actor invariant over the exact sixteen frozen refined-foundation rules.
It changes no old module, transition, invariant, source map or proof receipt.

The classifier marks only legacy `W.StopWaiting` and refined
`Idle ... LockedStopPending` as pending stop calls. Every actor in those
phases must have a physical typed-reference thread fitting `Get`: waiting,
held-reader or retained left reply. Every other actor, including an absent
task, must be available for a new call (Idle or Returned). This is an exact
phase-indexed stop property, not a replacement for queue or mutex invariants.

The proposed preservation proof checks all sixteen actual refined rules:
fresh Get invocation establishes fit; an actual stop tick preserves the
selected fit and frames other actors; consuming a retained true/false reply
establishes availability at the new nonpending phase. Every queue, count,
mutex or local-control rule preserves the physical stop reference, with the
exact classifier update checked. It does not use a post-state invariant as
an execution premise.

Initialization comes from an actual initialized old `W.Runs` prefix. Existing
`S.reachable` supplies availability outside old StopWaiting. A new pending-fit
proof checks the twenty-four actual old constructors: only `stop_invoke` and
`stop_tick` need Get-fit reasoning; the others preserve or select nonpending
control. Generic old `H.history` alone is insufficient because it erases the
request kind. No `Future` premise is needed for this pending-only fit proof;
the reused availability theorem retains its own existing initialization
argument. The pointwise refined embedding makes the old and new classifiers
agree without functional extensionality.

Separate theorems derive the actual typed-reference history of every refined
run from its concrete setters/invocations/ticks. Existing `H.trace` then
preserves the existence of `P.Good` from the old initialized history. The
combined `initialized_history` concludes the new stop invariant and an actual
good reference; it assumes neither a final reference value nor a complete
worker/nextReady endpoint. It makes no claim that a retained reply equals a
later shared value under arbitrary interference.

The complete 1727-module source map adds exactly this module to the frozen
1726 foundation. All prior rows and the independent 628 source package remain
unchanged. There are 23 proposed proof statements and 19,775 dependency edges.

The held-entry operation still belongs to the explicit new runtime relation.
This stop slice does not close the old Entry/Runs-to-C.Step gap or prove old
W recurrence. The richer queue/count/mutex/record invariant, mixed global
preservation, held-reader coherence under all foreign steps, source-authorized
notifications and all affected waiter control updates, main/legacy integration,
constructive holder scheduling, full worker termination and native identity
remain open. No proof tool has run for this candidate. Source readiness,
proof acceptance and full-port completion remain false.
