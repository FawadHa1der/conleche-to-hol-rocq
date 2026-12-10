# Independent source review of four main1722 suffix modules

No concrete new defect was identified in the reviewed source. No proof patch is
proposed. This is line-level source review, not Rocq elaboration, compilation,
assumption checking, or kernel acceptance. No canonical proof source was edited.

All four reviewed files match both frozen v2 source pins and dependency records:
`SourceSchedulerQueueActorHeldReadPhases` (ordinal 1715),
`SourceParallelWorkerWaitEntryPhases` (1716),
`SourceParallelWorkerHeldCountContinuation` (1717), and
`SourceSchedulerQueueActorHeldReadValue` (1721). The exact hashes and finite source
dependencies inspected are recorded in `review.json`.

The separate known `SourceParallelWorkerQueueMutexAvailability` exception is
ordinal 1714: current `a0cd01bf…466f4da` differs from frozen `fb07e024…15a53e4`.
Only its helper interfaces were used here; this review does not clear that
repair, the failed attempt, or the remaining suffix modules.

## Held-read phases

- Lines 90–118 map all five phase constructors to the existing command/tick
  relation and exact selected local. The dispatch/invoke/resume/finish branches
  explicitly unfold `Q.caller` before rewriting the local hypothesis where
  needed. The tick refresh retains the actor table by definition.
- Lines 139–175 preserve validity, quietness, held ownership, transaction absence
  and other callers' protocol. The mutex and count-fit conjunction projections
  agree with `RawDeferredState.Valid`, `ConcurrentRefs.Valid`, and the selected
  reading caller's `Valid` definition. Line 174 explicitly unfolds `Q.caller`;
  it does not repeat the hidden-caller rewrite pattern at the failed boundary.
- Lines 185–215 use the unchanged idle-read setter and actual acquisition
  result. Held ownership and absence of a transaction follow from acquisition
  plus shared validity; neither is substituted with an unowned-mutex premise.
- Lines 246–261 explicitly unfold `Q.caller` before obtaining count availability
  at line 251. Dispatch preserves the shared reference, so the invocation and
  owner-phase theorem have the expected reference argument. Lines 263–335 lift
  actual reference ticks, retain the returned reply and compose two prefix and
  two suffix steps with at most five progress ticks: the claimed bound is nine.

## Wait-entry phases

- Lines 47–66 and 89–114 use transparent nested state constructors/setters.
  Their queue/stop/count projections reduce to the stated fields. Acquisition
  is conditional on `M.acquire … = Some acquired`; ambient preservation retains
  the caller local, and `before_acquire` supplies transaction absence.
- Lines 150–183 compose an invocation, actual stop ticks and reply. The
  `stop_twice` rewrite joins the nested setter endpoints; `S(S(length events))`
  is one invocation plus the tick count plus one reply. Only `answer=false`
  invokes the held-count entry theorem.
- Lines 213–247 obtain request availability and stop-reference resources from
  the same initialized old prefix. The selected queue-returned local survives
  mutex updates definitionally. Enter/request/acquire contribute three steps,
  giving `5 + length events` with the stop interval. No acquisition fairness or
  arbitrary foreign outer-PC scheduling is established.

## Held-count continuation

- Lines 38–59 reconstruct the nested caller with `Ambient.same` and `C.same`;
  queue updates retain the stop reference, workers, origins, drain, main PC,
  live/self/counters and pending-record fields. The helper definitions match
  those setter equations.
- Lines 70–94 lift an actual `L.Step` into that same worker runtime. The explicit
  state reconstruction and `destruct out` at lines 82–84 connect the local
  invariant without asserting a new outer-worker transition.
- Lines 122–156 use `queue_same`/`queue_twice` to lift the full local history and
  preserve all frames. The `L.complete` conjunction destructuring matches its
  bound, trace, invariant, retained reply, projection, stable frame and other-
  local results. Lines 161–171 expose the routing projection before rewriting
  the stable-routing equality into the caller's record-array frame.
- Lines 177–213 retain the actual acquisition condition and split on the actual
  stop reply. Only its false branch constructs a count endpoint. The stop reply
  follows from `G.Call` and the first frame projection; origin follows from the
  workers frame. The arithmetic bound is `5 + 5 + 9 <= 19`.

## Held-read value

- Lines 35–53 select the count-good and count-safe components of
  `ConcurrentRefs.Valid`. `L.inactive` reduces `count_permit` to `None`, so the
  read-only tick theorem receives the required no-writer premise.
- Lines 55–69 inspect actual `ReadEvent` constructors: Silent/Read preserve
  control, while Modify/Swapped contradict the read-only event condition.
  The value equality follows through the unchanged control projection.
- Lines 74–94 use a fresh invocation to eliminate a stale returned reply.
  At a tick, the observed-count equality exposes the exact returned reference;
  the reply-event split handles an old reply or an actual Read, and rejects a
  Swapped event. Resume/finish preserve the selected value by definition.
- Lines 112–130 require the actual ReadyRead-to-DoneRead history. They derive
  reply equality with the staged count and its initial value, `P.Good`, and
  idle tree size. They do not infer a returned value from the static invariant
  alone or claim that the physical cell must be occupied at the endpoint.

All four modules concern finite value-level source intervals. Native pointer/
CAS refinement, wait/wake/reacquire/unlock, recursion, scheduler fairness and
whole-worker termination remain outside these statements. The future serialized
Rocq run is still needed to resolve tactic/unification behavior and validate all
imports and proof terms. `proof_acceptance=false` and `full_port_complete=false`.
