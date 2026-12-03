# Worker queue/mutex connector, source preparation

`SourceParallelWorkerQueueMutexAvailability.v` is a separately named new
source module. It has not been compiled or kernel checked. It connects
resource invariants of the accepted worker prefix to the actual existing
`WaitBoundary`; it does not extend that boundary with wait execution.
Historical acceptance counts and `full_port_complete=false` remain unchanged.

The proposed exports are:

- `protocol_reachable`: every queue caller in the initialized existing outer
  worker history obeys `SourceSchedulerQueueActorMutexExecution.Valid`.
- `tracked_reachable` / `selected_returned`: an actor outside `PopRunning`
  has an actual queue local `Ready(Return answer)`. The tracking invariant
  also covers unallocated actors, and spawn uses the existing allocator's
  `Future` invariant to prevent overwriting an outstanding pop.
- `selected_free`: combine that returned local with the actual all-caller
  protocol to derive the same actor's mutex phase `Idle` or `Released`.
- `wait_request`: at an actual initialized `WaitBoundary`, construct the
  primitive request result; it changes this actor to `Acquiring` and preserves
  the mutex's actual current owner. This theorem does not assert acquisition
  succeeds or insert a new step into the old outer machine.
- `selected_count_available` / `wait_resources`: combine the actual returned
  local with initialized scheduler `Quiet` to derive availability of the raw
  deferred-count reference nested in the same runtime. The possible Get result
  is constructed from that available phase; no whole-read endpoint, count
  value, stopped flag or independently initialized replacement cell is assumed.

## Preservation argument

The protocol proof handles all 24 existing outer constructors. Concrete
record, cursor and dependency-counter changes retain queue locals and the
full raw/transaction state; these frames are derived from their actual update
definitions. The record case decodes `SourcePromiseConcreteRecordStep.run`
and exposes its `installed` update. No desired post-state frame is added as a
premise to the final initialized-history theorems.

Pointwise queue-local frames rewrite each after-caller as a rebase of its
before-caller. Full raw equality supplies exact mutex-phase equality for the
accepted rebase theorem. This avoids a new functional-extensionality axiom.

Pop operations receive different treatment. Their selected primitive steps
map directly into `SourceSchedulerQueueActorExecution.Step`, then use
`MutexExecution.one`. They can acquire, release or notify on the actual
mutex; no false whole-raw frame is asserted. Pop entry uses the actual returned
local and `QueueActorCallEntry.protocol`. A selected pop command changes only
its own queue local; physical count/tree ticks preserve every local.

The returned-local tracking proof follows actual outer PCs. Pop entry marks
the actor active, active pop steps preserve foreign locals, and pop return
supplies the real returned queue local. Record/cursor/dependency-counter
updates preserve every queue local. Spawn's freshness fact is derived from
initialized allocation history rather than added to a machine constructor.

The count-availability proof uses `WorkerClaimMachine.initialized_scheduler`
and its `Quiet` component for the same selected scheduler. The reference is
exactly `count_ref(raw(shared(W.scheduler s)))`; it is distinct from the
dependency-count array. The mutex is exactly the one in that raw scheduler's
deferred control state.

## Scope and remaining connection

`Idle`/`Released` describes this worker's phase, not absence of an owner.
Another actor may own the lock or the deferred-count cell at wait entry. The
request theorem intentionally preserves the current owner; it supplies no
fairness, acquisition-progress or termination assertion.

The all-caller protocol holds only for the old outer prefix. A returned queue
caller later holding or sleeping on the idle mutex would violate this stronger
invariant. The future wait machine must use the separately reviewed
phase-sensitive design in `worker-wait-next-design-v1.md`, retaining raw
validity and quietness while tying each idle-reader grammar exception to its
actual source PC. The prepared module does not perform the count read before
the source acquires the lock and checks stop, and does not replace source
short-circuit evaluation.

The frozen stop-availability source and all its evidence remain unchanged.
All 4,440 historical Main source hashes have also been rechecked unchanged.
Independent review and exact plan/source hashes are recorded separately;
neither source scanning nor source review is proof acceptance.

## Prepared combined Linux check

The new target alone has a provisional closure of 1,713 modules: 1,712
historically accepted prerequisites plus this new source. It shares all those
prerequisites with the frozen stop module. The separately named combined plan
`worker-wait-prerequisites-linux-dependencies-v1.json` therefore has 1,714
modules, with both new modules listed as targets and 19,517 local import edges.
The combined source-pins file records all exact module hashes. It does not
replace the frozen one-target stop plan.

After independent source review and root authorization for the serial compiler
slot, the prepared command is:

```sh
source verification/cloud/activate-linux.sh
python3 verification/cloud/rocq_fresh.py \
  --plan verification/cloud/worker-wait-prerequisites-linux-dependencies-v1.json \
  --source-pins verification/cloud/worker-wait-prerequisites-linux-source-pins-v1.json \
  --prefix "$OPAM_SWITCH_PREFIX" \
  --build ../.proof-native/worker-wait-prerequisites-linux-fresh-v1 \
  --compile-rss-gib 12 --audit-rss-gib 16 --reserve-gib 7
```

This command has not run. Actual `coqdep` must confirm the provisional graph,
and the fresh driver must preserve every compiler/kernel receipt and failure.
Recheck cgroup memory and disk before admission. A successful recursive audit
of both targets and their prerequisites, empty unsafe-assumption categories,
and separate source-correspondence review are required before accepting new
proofs. Such acceptance would still leave literal wait execution, notification
safety composition, fairness, installation/result handling and native identity
open.
