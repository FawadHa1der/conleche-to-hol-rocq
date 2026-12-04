# Held deferred-count read: source preparation

`SourceSchedulerQueueActorHeldReadPhases.v` is a separately named source draft,
SHA256 `a29f248cf38160b0f02708430e76fe36fe33ab62e56818168e4d895eced24f64`.
It contains 21 proposed proofs and has not been compiled or kernel checked.
Independent source review is pending. Historical acceptance counts and
`full_port_complete=false` remain unchanged.

The narrow source obligation is the `sc.deferredN.get` operand at pinned
standalone `ConLeche/Driver/ParInstall.lean:562`, within `nextReady:550–565`,
commit `e3fd221f1e43826653e210ff725fb2cc3e0d93f0`. It occurs after lock acquisition
and the false result of the second stop read. This draft isolates the count-read
interval; it does not yet prove that an outer worker selects that interval in
the correct branch/order.

The accepted ordinary queue-caller grammar permits `ReadCount` in its `Free`
mode. An idle worker instead owns the scheduler mutex while reading this count.
Keeping the caller returned throughout an outstanding read would violate the
accepted `Quiet` invariant. The new module resolves this local representation
problem without editing either accepted invariant: it stores an explicit read
PC and requires the selected queue local to match that PC exactly.

The five phases are:

1. `ReadyRead`: `Ready(ReadCount next)` before caller dispatch.
2. `DispatchRead`: `Reading(Running(ReadCount next))` before Get invocation.
3. `PendingRead`: `Reading(Pending next)` while the actual reference ticks.
4. `ResumeRead value`: `Reading(Running(Return(Some value)))` after consuming
   the physical retained `Returned(inl value)` reply.
5. `DoneRead value`: `Ready(Return(Some value))` after caller return dispatch.

`next` is the fixed continuation `Return(Some value)`, not an arbitrary
read/write continuation under an exemption. Each transition projects to the
unchanged `SourceSchedulerQueueActorExecution.Step`. The physical count tick
constructor retains both the real primitive tick and `observe_count` result;
the selected source branch consumes the retained reply, not the current cell
value. The reference is the count reference nested in the same raw deferred
scheduler state. No replacement reference or independently initialized runtime
is introduced.

At every intermediate phase, the new invariant retains the existing global
queue `Valid` and `Quiet`, including raw validity and `Related`. It requires
the selected actor's real mutex phase to be `Held`, the same shared transaction
to be absent, and every other active caller to satisfy its unchanged mutex
protocol. The selected actor's exception is determined by its exact read PC
and local control, not by a supplied arbitrary exemption set.

The proposed proofs establish:

- `actual`, `one` and `projection`: each explicit read microstep is an accepted
  physical queue step, and the new invariant is preserved throughout a path.
- `owner` and `inactive`: real ownership and inactive deferred transaction
  state follow from held phase and the unchanged raw/global invariant.
- `pending_fit`: the outstanding Get's actual `Fits` predicate follows from
  the selected pending local and ordinary global validity.
- `returned_protocol`: the ordinary active-caller protocol holds again at the
  returned endpoint, while this idle worker may still own the mutex.
- `acquired_entry`: from the existing global invariant and returned caller,
  an actual successful `acquire` derives ownership and transaction absence.
  No separate assumption that the mutex is unowned or transaction is absent
  is added to this theorem. This is a resource-entry lemma, not an outer-PC
  transition that skips the stop test.
- `start`, `tickable`, `ticks` and `finish_read`: construct dispatch, invocation,
  each physical count tick, retained-reply resumption and final dispatch
  separately. All foreign private locals are retained, and the actual mutex,
  routing, transaction and tree-reference fields remain unchanged.
- `complete`: constructs a schedule of at most nine steps: two administrative
  start steps, at most five primitive ticks, and two return steps. It uses
  `SourceTypedRefGetProgress.complete` and explicitly lifts its individual tick
  history. None of the existing opaque whole-read `complete` theorems is used
  as an assumed endpoint or shortcut.

The finite schedule may first tick a foreign reference holder. This is an
actual reference/queue execution fact; this draft does not yet derive that
holder's enclosing outer worker PC or select it through an extended worker
machine. It also does not permit arbitrary foreign queue, idle-mutex,
record/cursor/counter or routing steps between these administrative phases.
Preservation under those broader interleavings remains a separate bridge.

The existing two source drafts remain unchanged:

- `SourceParallelWorkerStopAvailability.v`, SHA256
  `484c1340ebb6fd1d82b784ed52c9390412b71e0ce6b08349e988321beb7db3cb`.
- `SourceParallelWorkerQueueMutexAvailability.v`, SHA256
  `fb07e024922de49bbb5a14d7a76cb87bb44902ebb277e2e37d4b7b05915a53e4`.

Their initialized-worker stop/mutex/count availability results still need
composition with the actual new outer wait PCs. In particular, acquisition,
the second stop invocation and false reply, the selected count interval,
conditional wait, wake/reacquire, unlock and recursion to full `StopBegin`
must be connected on the same combined state. The old `WaitBoundary` is not
silently extended by this draft. No fairness, wakeup progress, whole-worker
termination, native reference identity or full-port claim follows.

Source-only validation rehashed all 4,440 historical Main sources against the
immutable Main checkpoint; none changed. The prior draft sources and their
frozen plans also match exactly. The dependency parser produced a new combined
three-target plan with 1,715 modules and 19,551 local import edges: 1,712
historical prerequisite source hashes plus the three source-only drafts.
Balanced `Proof`/`Qed` and absence of admissions/axiom declarations were scanned;
these observations do not establish elaboration or kernel acceptance.

New prepared artifacts:

- `worker-held-count-phases-source-preparation-v1.json`.
- `worker-held-count-phases-linux-dependencies-v1.json`, SHA256
  `3cd695892c891c54cdac9b7b3602d54214e34b5c1fd032a74b2b88cc84bae58a`.
- `worker-held-count-phases-linux-source-pins-v1.json`, SHA256
  `b08a6de2eae00da968f3def7558ec56952b2a2e13378822ec8f743573ff0dbbe`.

After independent source review and coordinator assignment of a serial proof
slot, the combined fresh check can use the frozen `b640fdbc...` driver:

```sh
source verification/cloud/activate-linux.sh
python3 verification/cloud/rocq_fresh.py \
  --plan verification/cloud/worker-held-count-phases-linux-dependencies-v1.json \
  --source-pins verification/cloud/worker-held-count-phases-linux-source-pins-v1.json \
  --prefix "$OPAM_SWITCH_PREFIX" \
  --build ../.proof-native/worker-held-count-phases-linux-fresh-v1 \
  --compile-rss-gib 12 --audit-rss-gib 16 --reserve-gib 7
```

This command has not run. Recheck actual cgroup headroom and disk for admission;
actual `coqdep`, fresh compilation, full recursive kernel checking, four empty
unsafe-assumption categories, and a separate statement/correspondence review
remain required. Preserve every failure and source revision. No accepted source,
invariant, transition, kernel boundary or completion flag has been changed.
