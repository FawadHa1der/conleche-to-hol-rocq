# Main Rocq continuation and fresh Linux replay

This is a source review and build plan, not proof acceptance. The authoritative
Main checkpoint is `verification/logs/rocq-parallel-worker-claim-machine-closure-checkpoint.json`,
SHA256 `e1dc5419c741e412f9c1c0631de22b3559946065bd3634b541bb48f346cdec7d`.
It records 4,440 cumulative target-checked modules and only 3,299 in the last
full recursive audit. All 4,440 current sources match its source hashes.
Historical object hashes and archived macOS compiler receipts are not Linux
build outputs. `full_port_complete` remains false.

## Actual next mathematical obligation

Connect the saturated `nextReady` wait to the same outer worker-PC machine.
The pinned upstream definition is
`../upstream-con-leche/ConLeche/Driver/ParInstall.lean:550–565`, SHA256
`81cb17cb6680554b59f3b95d4ef2865814f32d7d714178612caa8d0a4d6df787` at
standalone commit `e3fd221f1e43826653e210ff725fb2cc3e0d93f0`.
Its saturated branch locks the scheduler mutex, reads stop, conditionally reads
the deferred count, conditionally waits, unlocks, then recursively calls
`nextReady` with the retained cursor bounds.

`SourceParallelWorkerCounterAvailability.selected_saturated` currently derives
an actual step into `WaitBoundary timing (S low) high` from initialized history.
`SourceParallelWorkerClaimMachine.Step` contains no continuation from this PC.
The next useful result is a selected-PC refinement of those literal wait
operations, deriving the branch from the actual returned stop/count values and
resuming at the existing `StopBegin` entry after unlock. This is proposed work;
no new theorem or checked proof is claimed here.

The required inputs already have exact source pins in
`main-linux-source-pins-v1.json`:

| Existing source/theorem | Use and remaining connection |
| --- | --- |
| `SourceParallelWorkerCounterAvailability.selected_saturated` | Supplies the initialized-history entry to `WaitBoundary`; preserves the actual outer state. |
| `SourceParallelWorkerCursorAlignment.selected_bounds`, `reachable` | Supply cursor/outer-local correspondence, including exhausted bounds. |
| `SourceParallelWorkerClaimAllocation.reachable_origin`, `reachable_ordered` | Supply abstract actor origin and allocation facts; do not identify native threads or addresses. |
| `SourceParallelWorkerRecordAvailability.reachable`, `begin_free`; `SourceParallelWorkerCounterAvailability.reachable` | Existing pending-record and dependency-counter invariants must survive the new steps. Dependency counters are distinct from the deferred queue's count reference. |
| `SourceParallelCallerMachine.stop`, `SourceParallelWorkerClaimMachine.scheduler` | Select the actual stop cell and scheduler from the combined runtime; do not introduce independent replacement cells. |
| `SourceSchedulerRawDeferredState.raw`, `SourceDeferredConcurrentRefs.count_ref`, `SourceSchedulerDeferredLock.mutex` | Select the actual deferred-count reference and the same scheduler mutex through the raw queue state. Preserve its transaction/physical queue relation. |
| `SourceSchedulerStopWaitRefExecution.Step`, `SourceSchedulerStopWaitMutexExecution.Step` | Supply an isolated reference/mutex handshake model; its projection must be derived from the selected outer steps. |
| `SourceSchedulerStopWaitExecution.no_lost_wakeup`, `SourceSchedulerStopWaitPrimitiveTraces.history` | Supply conditional safety and primitive traces after that projection. They do not supply outer-PC placement, fairness, wakeup progress or termination. |

First derive wait-entry reference availability and the worker's released/idle
mutex phase from initialized execution; a successful acquisition cannot be
assumed while another actor holds the lock. Notifications and other actors'
steps must retain their actual shared-state effects. The isolated handshake's
`Again -> Acquire` abstraction must not replace the source's full recursive
`nextReady` entry, which checks stop and the deferred queue before attempting
another saturated wait. The combined machine's foreign-step projections and
preservation proofs must be extended for every new constructor.

## Other open boundaries and draft status

All tracked `SourceParallel*`, `SourcePromiseSelected*` and `SourceScheduler*`
modules are already in the accepted 4,440-source manifest. Their remaining
`Uncompiled draft` comments and older source-proposal JSON labels are historical;
they are not fresh pending compiler tasks. No source-reviewed, uncompiled
worker/Main extension beyond that manifest was located.

`InstallBoundary`, `Returning` and Main `RegisterDrain` are still terminal in the
combined worker machine. `SourceParallelRuntimeControlledInstall.complete`
provides a lower-level constructed installer execution under explicit entry
resources and earlier-slot availability, but does not derive those premises
from the combined worker PC. `SourceParallelMainStoredDrain.stored_finish`
assumes a finite stored drain execution and constructs the successful flush
trace; it is not a theorem deriving the whole Main trace. Actual returned-worker
result storage, commit/callback/cleanup control, marked installation, IO errors,
native references/task/thread identity, actor-to-live-lane transport, fairness
and termination remain separate obligations.

The only non-Agua/non-X64 source outside both named accepted manifests is
`BasisActiveRecursorDispatch.v`; it is not part of this worker/Main continuation
plan, and no review or acceptance is inferred for it. Forty-four other such
sources outside the Main manifest belong to the accepted conagua source
manifest rather than to fresh Main work.

## Replaying all 4,440 modules without inflating the audit scope

The prepared `main-linux-dependencies-v1.json` explicitly names **all 4,440
modules as targets**, and its provisional local dependency closure contains
exactly those 4,440 modules and 82,729 edges. The compile list in `rocq/verify.sh`
has the same exact set. `main-linux-source-pins-v1.json` contains the complete
module-to-source-SHA256 map from the immutable Main checkpoint. Of these, 343
already occur in the fresh driver's conagua provenance table and 4,097 require
these additional explicit Main pins; the overlapping hashes agree.

The initial planner rejected five files because it mistook the qualified
constructor `C.Load` for a vernacular `Load` command. The refusal remains in
`main-linux-source-closure-v1.json`. A narrow period-boundary correction and eight
source-only regression tests now distinguish those constructors while retaining
actual `Load` and unsupported `Require` rejection. The corrected plan, hashes and
test evidence are recorded separately in `main-linux-source-closure-v2.json`.
Actual `coqdep`, compilers and kernels have **not** run for this Main plan.

After pinned Linux toolchain readiness and review, a fresh full replay can use:

```sh
source verification/cloud/activate-linux.sh
python3 verification/cloud/rocq_fresh.py \
  --plan verification/cloud/main-linux-dependencies-v1.json \
  --source-pins verification/cloud/main-linux-source-pins-v1.json \
  --prefix "$OPAM_SWITCH_PREFIX" \
  --build ../.proof-native/main4440-linux-fresh \
  --compile-rss-gib 12 --audit-rss-gib 16 --reserve-gib 7
```

The build directory must be new, or a verified same-identity resume must be used.
The 12-GiB compiler cap reflects recorded Main peaks; the driver's default
4-GiB cap is not an adequate demonstrated budget for this batch. A complete
fresh recursive replay peak remains unknown. Recheck actual container memory
and disk first and retain any resource refusal; do not lower proof requirements.

The fresh driver must successfully compare both the actual `coqdep -sort` order
and dependency adjacency with the complete source plan, compile every planned
source using the pinned libraries, preserve source/object/command receipts, and
invoke independent recursive `coqchk` over every listed target. All four unsafe
assumption categories must be empty with no resource or monitoring failure.
A smaller target replay, the eight newest modules alone, or a target audit using
unchecked imported objects cannot be reported as a fresh 4,440-module audit.
Even a successful full recursive replay only establishes the stated source and
kernel scope; it does not close the remaining correspondence obligations or
justify full-port completion.
