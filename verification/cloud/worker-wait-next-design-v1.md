# Next worker-wait prerequisites: source-level design

This is a design review, not an implemented or checked theorem. The prepared
`SourceParallelWorkerStopAvailability.v` and its source/plan evidence remain
frozen. No accepted source, invariant or completion boundary changes here;
no compiler, `coqdep` or kernel was launched. `full_port_complete=false`.

## Smallest next outer-prefix lemma

Use a new module, provisionally
`SourceParallelWorkerQueueMutexAvailability`, with this invariant over the
existing unmodified `SourceParallelWorkerClaimMachine` (`W`):

```coq
Definition Protocol s :=
  SourceSchedulerQueueActorMutexExecution.Valid
    SourceParallelInstallBody.Packet (W.scheduler s).

Theorem step before actor after :
  W.Step ds hash base gate jobs sharedId noMark before actor after ->
  Protocol before -> Protocol after.

Theorem reachable stride programs actors after :
  W.Runs ds hash base gate jobs sharedId noMark
    (W.initial ds hash base gate jobs stride programs) actors after ->
  Protocol after.
```

The new `Protocol` concerns scheduler resources only, so its step theorem
does not need the allocation `Future` premise. The concrete proof cases are:

- `pop_enter`: apply `SourceSchedulerQueueActorCallEntry.protocol` using the
  constructor's actual `Ready(Return previous)` premise. This theorem derives
  the entry's free phase from the old protocol; no fresh owner premise is added.
- `pop_primitive`: destruct `SourcePromiseSelectedQueuePrimitives.Step`, map
  its three constructors to `SourceSchedulerQueueActorExecution.Step`, and use
  `SourceSchedulerQueueActorMutexExecution.one`.
- Record invocation/ticks: decode `SourcePromiseConcreteRecordStep.run` and
  retain exact queue-local and raw-mutex frames of its installed scheduler.
- Cursor and dependency-counter operations: their scheduler updates retain
  the actual raw mutex and every queue local; transport the protocol through
  those concrete projections.
- Other outer constructors: the selected scheduler is unchanged.

This is a stronger invariant for the **existing prefix only**. It is false
for a returned queue control whose actor later holds or sleeps on the idle
mutex, so it must not be advertised as the invariant of the eventual extended
wait machine.

The next small connector, in a separate module, is a queue-local tracking
invariant: every actor outside outer `PopRunning`, including absent actors,
has `SourceSchedulerQueueActorState.Ready(Return answer)` for some answer.
Its proof resembles the prepared stop-availability induction: spawn uses
actual freshness, pop entry marks the actor busy, selected pop primitives
preserve foreign locals, and pop return supplies the physical returned local.
Record/cursor/dependency-counter steps preserve every queue local.

Together those two connectors and the already derived initialized queue
`Quiet` establish, at the actual `WaitBoundary`:

- `SourceSchedulerQueueActorCallerProtocol.returned`: the **same actor's**
  scheduler-mutex phase is `Idle` or `Released`;
- `SourceSchedulerActorQuiet.count_available`: Get is invokable on the **same
  raw deferred-count reference** nested in the scheduler.

This does not establish that another actor does not own the mutex. A request
can be derived from `Idle`/`Released`; acquisition must remain an actual
successful `SourceSchedulerMutex.acquire` transition. After a successful
acquisition, the accepted `SourceSchedulerIdleMutexFacts.before_acquire`
already derives `active=None` and `transaction=None` from raw validity and the
primitive result in the pre-acquisition state. Transfer those facts through
the actual `apply_mutex`/`sync` update using its unchanged active/transaction
fields. The new extension should use that theorem and those frames, not add
the conditions as unexplained source guards.

## Minimal phase-sensitive held-count model

The concrete intermediate representation can reuse the accepted queue local
`Reading(SourceSchedulerCountReadCaller.Pending next)`, where
`next value = Return(Some value)`. That local makes `State.Quiet` appropriate:
the selected pending reader suspends the ordinary available-reference
condition, while `State.Valid` carries its actual `Fits Get` requirement.
There is no need to weaken raw `Related`, count validity, tree validity or
other actors' quietness.

The invariant that must change is the **new extension's** selection of which
caller needs the queue lock grammar. Define a separate predicate using its
actual wait-PC table, not an independently supplied exemption set:

- Keep `SourceSchedulerQueueActorState.Valid` and `Quiet` for every actor.
- For active queue locals whose actor is not at the extension's selected idle
  count-read PCs, require the existing caller mutex protocol unchanged.
- For the selected idle-read actor, require its exact queue local/read phase,
  `Fits Get` while pending, retained `Returned(inl value)` before branching,
  and the **same** mutex's `Held` phase and owner. Keep the raw transaction
  absent during this owned idle section, deriving entry from actual acquire.
- The PC-linked exception covers every idle-read administrative phase:
  `Ready(ReadCount next)`, `Reading(Running(ReadCount next))`,
  `Reading(Pending next)`, and `Reading(Running(Return(Some value)))`.
  Restricting it to `Pending` leaves the same Held-versus-Free conflict at
  dispatch and resumption. It ends at `Ready(Return(Some value))`, where
  ordinary active-only protocol makes no claim about the returned caller.
- Preserve source timing/cursor bounds and `WaitBoundary` origin through the
  administrative read dispatch. Restore the selected queue local to a
  returned control before condition wait or unlock. Do not re-enter ordinary
  `PopRunning` or allow arbitrary queue commands under the exemption.

Useful small constructive lemmas for such a new module are `start`, `tick`
and `resume`, each returning actual selected primitive steps and the new
invariant. They can use the existing individual foundations:

- `SourceSchedulerQueueActorIdleRead.enter`, `.valid`, `.quiet`, `.other`:
  select the exact idle-read program without replacing shared resources.
- `SourceSchedulerQueueActorReadProgress.start`: its proof constructs the
  administrative dispatch and Get invocation as two actual queue steps, with
  the selected phase `WaitingGet`, foreign-local frames and stable mutex,
  routing, transaction and tree reference. Expose those intermediate phases
  when placing them into the outer machine rather than assuming an opaque
  whole-read path.
- `SourceSchedulerQueueActorCountTicks.tick`: construct each actual count tick
  with `observe_count`, preserve raw validity/quietness and all queue locals,
  and preserve the exact mutex/routing/transaction/tree frame. The supplied
  actor must still be selected by the extended outer PC or a genuine foreign
  outer operation; this lower-level lemma alone does not place that actor.
- `SourceSchedulerQueueActorReadProgress.resume`: consume the actual retained
  reply and construct the two administrative steps restoring the returned
  local. Branch on that retained natural, not the current cell value.
- `SourceSchedulerQueueActorCallerProtocol.one` and
  `SourceSchedulerQueueActorMutexOther.phase`: preserve other active callers'
  existing protocols. `SourceTypedRefAwait` and the raw count-await lemmas
  preserve the selected reader's pending type across foreign reference steps.
- `SourceSchedulerIdleMutexActions.other_awake`: preserve a held idle reader
  across foreign mutex/notification steps. Notifications must retain their
  real effects on sleeping actors; those effects cannot be erased globally.

The accepted primitive already provides the useful exact fact
`SourceTypedRefAwait.read_event`: a physical `Read` event produces
`Returned(inl value)` in that same transition. The separate source branch
still must inspect that retained reply.

## Exact composition gap

The selected held-count reader cannot satisfy ordinary
`SourceSchedulerQueueActorActiveProtocol.Valid`: its read local is active,
but `SourceDeferredCallerLockGrammar.read` permits only `Free`. Keeping its
local returned would instead violate `Quiet`. A new phase-sensitive
invariant, tied to the extension's real PC, resolves this representation
issue without relaxing an accepted theorem.

There is still work beyond defining it: prove preservation across each
selected and foreign microstep, derive entry resources from initialized
combined history, and extend pending-record/counter/cursor/foreign-caller
projections. Existing `W.caller_history` and `W.initialized_scheduler` cannot
simply be reused as though the newly selected idle-read entry were an old
`W.Step`; it is not. The completed whole-read theorem
`SourceSchedulerQueueActorIdleRead.complete` must not become an assumed
endpoint premise in the new source machine.

Only after those bridges should the outer machine connect wait/sleep/wake/
reacquire/unlock to the full recursive `StopBegin` entry, then derive its
projection into `SourceSchedulerStopWaitExecution` on the same stop/count/
mutex state. Safety of that projection would still not prove fairness,
wakeup progress, whole-worker termination or native reference identity.

Independent source-level sanity review found no design blocker. It specifically
checked the pre/post acquisition distinction and complete administrative-phase
coverage above. This does not establish that the proposed invariants preserve
under the eventual extended step relation; those proofs remain to be written.
