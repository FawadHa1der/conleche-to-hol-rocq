# Main1722 QueueMutex repair and remaining suffix source review

The QueueMutex proof-only repair is already present at
`a0cd01bf4a4a17b8cb6295ea0b54e0ad6cb5cf764c511c9fc7e44f239466f4da`.
This review independently finds the repaired argument ready for a fresh Rocq
attempt at source level. It does not establish elaboration, compilation, kernel
acceptance, a reusable failed prefix, or full-port completion. No canonical proof
source was changed and no proof tools or archive jobs were run.

The retained failure scope records actual outer exit1, failure at position1714
and line302, and1713 completed markers (269 reused +1444 freshly compiled). The
error is the missing literal `Q.actors Packet (W.scheduler s) actor` rewrite
subterm in `Quiet`, not a memory refusal. The failed generation remains preserved
under archive SHA `b8d4cc78325b2f375dfc9fd94f491fdf2559fcae33c61cffc76046e690968e1c`.
This review reads preserved source and metadata only; it does not independently
reopen or reverify that archive or the old running-generation artifacts.

## Repaired theorem

`selected_count_available` keeps exactly the original statement and premises.
`initialized_scheduler` supplies the same actual scheduler's ambient `Valid`:
queue validity, then queue `Quiet`, then active protocol, restricted modifiers
and finite mutex state. Thus `proj1 (proj2 Physical) actor` selects precisely
`ActorQuiet.Valid Packet actor (Q.caller Packet actor (W.scheduler s))`.

`Q.caller` is definitionally `Q.assemble` of that scheduler's shared state and
selected actor. The new explicit `change` gives that convertible presentation,
so the returned-local equation rewrites a literal occurrence of the actor term.
On `Q.Ready (Return answer)`, `assemble` reduces to deferred-caller `Ready` with
the same shared state. The second conjunct of `ActorQuiet.Valid` is `CountReady`;
at `Ready`, that is `TypedRefQuiet.Quiet` of the same nested count-reference
thread. `Quiet` is exactly Idle or some Returned reply, definitionally the
unchanged `GetCall.Available nat unit actor (count_reference s)` goal.

The source check reconstructs the current file from the preserved original by
replacing only the failed one-line tactic with the reviewed explicit-change
lines. All other bytes, including all statements, imports, constructors and
premises, remain identical. The theorem supplies availability only; it does not
assert an unowned mutex, count zero, a completed wait, fairness or native pointer
identity. The actual Rocq tactic transition is still untested.

## Remaining eight source modules

The exact original suffix boundary is checked against the retained1713 origin
specification and the1722 plan. All eight modules after QueueMutex retain their
original1722 source hashes.

This reviewer read the three typed-reference modules and `CountDecision`:

- `SourceTypedRefAvailableFrames`: own Idle/Returned tick cases contradict an
  actual tick; foreign ticks use the existing thread-frame theorem. The history
  proof transports availability through the explicit thread equality before its
  recursive call. Invocation requires a distinct observer. No hidden caller
  wrapper is unfolded before rewriting a selected actor.
- `SourceTypedRefSwapObservers`: the caller's actual returned swap reply supplies
  availability directly; distinct observers use invocation framing and complete
  tick framing. No all-observer availability after swap is assumed.
- `SourceTypedRefReadOnlyValue`: `Safe None` excludes actual modify/swap events;
  silent/read refinement preserves the registered value. A fresh invocation
  excludes a stale initially returned reply, and the actual released event plus
  the reader-only trace identifies the answer. Initial swap derives stored-value
  validity and availability; it does not add a no-writer endpoint premise.
- `SourceParallelWorkerCountDecision`: owner/Held conversions explicitly use
  `change` before primitive rewriting. Invariant conjunction projections match
  the held-read definition. Count/stop setters preserve the independent fields
  used by the final proof; the fresh read and retained false stop reply supply
  the decision constructor. The source uses its retained count reply, with the
  current-count equation separately derived. The20 bound follows from5 fixed
  entry steps, at most5 stop ticks, at most9 count steps and one decision. Sleep
  entry is not wait return or recursive worker completion.

The separate reviewer covers `SourceSchedulerQueueActorHeldReadPhases`,
`SourceParallelWorkerWaitEntryPhases`,
`SourceParallelWorkerHeldCountContinuation`, and
`SourceSchedulerQueueActorHeldReadValue`. Its report is attached separately.
There is no additional concrete proof defect identified by this source review;
no speculative proof patch is proposed. This is a bounded source inspection,
not a guarantee that the remaining scripts elaborate.

## Concrete next action

The original `worker-count-decision-linux-source-pins-v2.json` still pins the
failed QueueMutex hash `fb07e024...`; the1728 held-count-interference map does too.
The later1736 stop-suffix map contains the reviewed `a0cd01bf...` exception.
The old1722 launch map must not simply be reused against changed source bytes.
Root must select a reviewed current source-map/closure and run the repaired
QueueMutex plus remaining suffix through the exact fresh compiler/kernel route.
Any1713 reuse requires the still-separate completed prefix certificate; this
review creates none. The same final recursive audits and correspondence work
remain required. `proof_acceptance=false` and `full_port_complete=false`.
