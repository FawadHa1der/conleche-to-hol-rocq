# Worker stop-reference prerequisite, source preparation

`SourceParallelWorkerStopAvailability.v` is a new separately named module.
It has not been compiled or kernel checked. Its 1,712 prerequisites are in the
historical accepted Main set; their historical receipts do not constitute a
fresh Linux build. All 4,440 historical Main source hashes were rechecked and
remain unchanged. Accepted counts and `full_port_complete=false` are unchanged.

The main exports proposed for checking are:

- `wait_entry`: from the initialized **combined worker machine** history and
  the actual selected `WaitBoundary` PC, derive that the actor can invoke Get
  on `SourceParallelCallerMachine.stop` of that same runtime. The theorem only
  establishes availability. It does not execute the second stop read before
  the source acquires the scheduler mutex.
- `selected_complete`: at the existing `StopBegin` PC, construct an actual
  combined-machine execution of Get invocation, at most five primitive ticks,
  and the returned-value branch. The target is exactly `Returning` or
  `PopBoundary` with the retained timing and cursor bounds. Every foreign
  worker's stored task is unchanged. This is finite-schedule existence, not
  universal progress, fairness, native identity or whole-worker termination.

The proof tracks every actor, including empty task slots: any actor outside
`StopWaiting` has an idle or returned phase in the **same shared stop cell**.
The spawn case uses the existing initialized allocation `Future` invariant
so a new task cannot overwrite a waiting worker. Other actors' calls/ticks use
the accepted physical thread-frame lemmas. The actual `Returned(inl answer)`
premise restores availability when a selected worker leaves `StopWaiting`.

`SourceTypedRefGetCall.complete` can first release a foreign reference holder.
It is not treated as a combined-machine theorem. The new `selected_tick`
derives that any actor with a possible stop tick must have a stored
`StopWaiting` PC: idle and returned phases cannot tick, and tracking excludes
every other outer PC. `ticks` then constructs the corresponding actual outer
steps and preserves the worker table pointwise. `selected_complete` derives
the primitive call from initialized shared-reference goodness and availability,
lifts every tick this way, and appends the physical-reply branch. It assumes
neither a whole-read endpoint equivalence nor an independently initialized
replacement reference. No functional-extensionality axiom is introduced for
the table frames.

## Correction to an earlier implementation outline

The accepted `SourceTypedRefProtocol.v:31–32` specifies a silent duplication
step from `HeldGet value false` to `HeldGet value true`, then a `Read actor value`
event **in the same transition that produces `Returned(inl value)`**. There are
no remaining Get ticks after that Read event in this value-level primitive
model. Therefore the isolated stop/count wait machine's Read linearization
does not precede physical return. An outer source branch must still select its
actual returned phase. This corrects a conversational outline, not any claimed
checked result; the prior committed continuation review is preserved.

## Exact remaining wait-branch work

Pinned standalone `ParInstall.lean:550–565` locks the scheduler mutex, reads
stop, short-circuits the deferred-count read, optionally waits and reacquires,
unlocks, then calls the full `nextReady` entry with retained bounds. The new
module does not add these steps. It closes the stop-availability prerequisite
in source only.

The independent resource review found two further derivable outer invariants
which are not yet connected:

1. Every initialized outer actor outside `PopRunning` has a queue local
   `Ready(Return answer)`. Pop primitive steps must preserve every foreign
   local; record, cursor and dependency-counter steps preserve all such locals.
2. Existing outer execution preserves the stronger all-actor
   `SourceSchedulerQueueActorMutexExecution.Valid`. The currently derived
   `AmbientExecution.Valid` only carries `ActiveProtocol`, which deliberately
   does not constrain returned callers' mutex phases.

Together with existing `ActorQuiet.count_available` and
`QueueActorCallerProtocol.returned`, those connectors can yield the actual raw
deferred-count Get availability and the same actor's mutex `Idle` or `Released`
phase. Neither property proves the mutex is currently unowned by another actor;
successful acquisition must remain an actual primitive transition.

There is a separate invariant obstacle during the held-mutex count read.
Leaving the scheduler local at `Ready(Return _)` while invoking the raw
deferred-count reference violates `SourceSchedulerQueueActorState.Quiet`.
Changing it to the ordinary queue `ReadCount` while holding the mutex conflicts
with `SourceDeferredCallerLockGrammar.read`, whose mode is `Free`.
`SourceSchedulerQueueActorIdleRead.complete` constructs a whole finite read
with the selected caller outside that grammar and restores ambient validity
at the endpoint. It does not provide the required interleaved outer-PC
invariant at every microstep. The full extension must expose a phase-sensitive
idle-read state/exemption and prove foreign-step preservation, including raw
queue/transaction relations. It must then derive the stop/wait safety projection
from the actual outer history. The isolated `no_lost_wakeup` theorem cannot
supply placement, fairness, wakeup progress or termination.

## Prepared Linux check

`worker-stop-linux-dependencies-v1.json` targets only the new module and gives a
provisional closure of 1,713 modules. `worker-stop-linux-source-pins-v1.json`
contains the exact closure hashes: 1,712 historical Main sources and the one
new source. The source-preparation JSON records the exact upstream, accepted
checkpoint, sources and plan hashes. The dependency scanner is not `coqdep`;
the fresh driver must confirm the actual dependency graph before compilation.

After independent source review and the root coordinator grants the serial
compiler slot, the prepared command is:

```sh
source verification/cloud/activate-linux.sh
python3 verification/cloud/rocq_fresh.py \
  --plan verification/cloud/worker-stop-linux-dependencies-v1.json \
  --source-pins verification/cloud/worker-stop-linux-source-pins-v1.json \
  --prefix "$OPAM_SWITCH_PREFIX" \
  --build ../.proof-native/worker-stop-linux-fresh-v1 \
  --compile-rss-gib 12 --audit-rss-gib 16 --reserve-gib 7
```

This command has not run. Recheck actual container memory and disk first.
All source/object/command receipts, failures and kernel results must be retained.
Acceptance requires a successful fresh recursive audit of the target and its
imports, empty unsafe-assumption categories, and separate correspondence review.
A successful result would still leave the full wait extension and the other
Main/runtime/native obligations open.
