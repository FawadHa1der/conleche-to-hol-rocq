# Worker stop availability: independent source review

Reviewed source: `rocq/SourceParallelWorkerStopAvailability.v`

SHA256: `484c1340ebb6fd1d82b784ed52c9390412b71e0ce6b08349e988321beb7db3cb`

Review scope: theorem statements, proof construction, selected primitive
placement, shared-reference identity, and source boundary. No compiler, kernel,
or proof replay was launched by this reviewer. This is source review only;
elaboration and kernel acceptance remain pending. `full_port_complete=false`.

## Result

The reviewed source is a useful prerequisite for the saturated worker wait
continuation. It does not add or replace an accepted machine, and its statements
do not assume the desired endpoint equivalence or a separately initialized stop
reference. No remaining mathematical gap was identified in the stated scope by
this source review. This is not a claim that the proof script has elaborated.

The initial source inspection identified two proof-script hazards: the final
equality in `waiting_actor` after destructing the worker table, and reliance on
an automatically named induction hypothesis in `append`. The reviewed revision
uses reflexivity for the first and explicit induction names for the second.
`projection` also avoids generated hypothesis names.

## Main checks

- `reference` selects exactly `SourceParallelCallerMachine.stop` from the
  existing combined worker state. The theorem carries the actual reference
  through `W.stopped`; it never creates a fresh independent cell.
- `Tracked` means that an actor outside `StopWaiting`, including an absent
  actor, has an idle or returned reference phase. `step` preserves this across
  all 24 existing outer step constructors. Spawn uses the independently
  established allocation `Future` invariant, preventing replacement of an
  occupied waiting slot. Foreign invocations and ticks use actual per-actor
  reference frame lemmas. Leaving `StopWaiting` uses its physical returned
  reply.
- `reachable` derives `Tracked` from the combined initialized history.
  `wait_entry` therefore establishes a real resource premise at the existing
  terminal `WaitBoundary`. It performs no premature second stop read before
  mutex acquisition.
- `projection`, `history`, and `reference_good` project actual combined steps
  into the accepted typed-reference semantics and derive reference goodness.
  Reference goodness is not an extra premise of `selected_complete`.
- `selected_tick` covers the foreign-holder issue: a successful physical tick
  contradicts the idle/returned alternatives of a non-busy actor, so it must
  belong to a stored `StopWaiting` worker. The proof then constructs that
  worker's actual `W.stop_tick` step and preserves the entire worker table.
  No independent primitive trace is assumed as an endpoint correspondence.
- `ticks` lifts every tick in a finite typed-reference execution to actual
  outer-machine steps, including ticks of a foreign holder. `selected_complete`
  derives the finite primitive read using the accepted Get progress result,
  constructs invocation, all lifted ticks, and the final `W.stop_reply`, and
  branches on the retained `Returned(inl answer)` value. The at-most-five bound
  counts primitive ticks; invocation and outer branch are additional steps.
- The existence of that finite legal schedule is not universal scheduler
  fairness or termination. Foreign workers may retain changed stop-reference
  phases while their outer PCs remain unchanged; the final theorem correctly
  frames the worker table rather than claiming the whole runtime is unchanged.
- No admissions, new axioms, parameters, or aborted proofs were found in the
  reviewed module. `Print Assumptions` commands are present for the key exports;
  their actual output remains to be checked during compilation and audit.

## Remaining wait connection

The source does not continue `WaitBoundary`, acquire or release the scheduler
mutex, read the raw deferred-count reference, wait/wake/reacquire, or recurse to
`StopBegin`. It does not prove notification safety, fairness, native identity,
installation, result publication, or the complete port.

Two further outer-history connections can provide the other wait-entry
resources: prove that actors outside `PopRunning` have queue control
`Ready(Return answer)`, and establish the stronger all-caller
`SourceSchedulerQueueActorMutexExecution.Valid` invariant for the existing
machine. The accepted `SourceSchedulerActorQuiet.count_available` and
`SourceSchedulerQueueActorCallerProtocol.returned` then provide actual raw
count invocation availability and the same mutex's idle/released phase.
Neither conclusion implies that another actor does not own the mutex.

The later interleaved wait machine needs a phase-sensitive resource invariant:
invoking the raw count Get while keeping a returned queue control violates the
existing global `Quiet` invariant, while representing a held-mutex idle read as
an ordinary queue `ReadCount` conflicts with its Free-only lock grammar.
`SourceSchedulerQueueActorIdleRead.complete` currently restores validity only
across a whole finite read; it cannot be used as an assumed outer endpoint.

## Reviewed foundation identities

| Source | SHA256 |
| --- | --- |
| `SourceParallelWorkerClaimMachine.v` | `50a02d9d10d55b6d65f960bfa5bdf2ba3916ca12b615fb59d568cb77fc443669` |
| `SourceTypedRefGetCall.v` | `d8f2870dca73b439303b539e72d92a1a50ba95ecd170de4d87f0d63263ad003f` |
| `SourceTypedRefTickRuns.v` | `8933cf8b048fea8539787371a40bb0c71aa334f2ee1f01ec66998d74c5d28e37` |

Fresh dependency-closure compilation and independent recursive kernel audit
must precede any new acceptance claim. Existing accepted sources and historical
checkpoint counts were not modified by this reviewer.

## Prepared plan and command review

The prepared dependency plan and source-pin map were checked read-only after
the source review. Both contain exactly 1,713 unique modules: the one reviewed
new target and 1,712 modules whose hashes agree with
`main-linux-source-pins-v1.json`. Every recorded path resolves to the matching
module beneath this repository's `rocq` directory; all current file hashes
match both maps. The plan's 19,485 local import edges remain within its exact
module set, and every dependency precedes its importer in the proposed order.
Re-running the existing source scanner in memory reproduced the entire plan
exactly. This confirms the scanner result rather than independently validating
Rocq dependency semantics. No `coqdep`, compiler, or kernel was invoked.

An additional read-only hash comparison confirmed all 4,440 sources in the
historical Main source-pin map remain unchanged. The only source-pin addition
is `SourceParallelWorkerStopAvailability` at the reviewed hash above. Both
`proof_acceptance` and `full_port_complete` are false in the prepared plan;
this review advances no accepted checkpoint or count.

The command in `worker-stop-source-review-v1.md` uses the reviewed plan and
explicit source-pin map, the activated pinned prefix, and the separate
`../.proof-native/worker-stop-linux-fresh-v1` build path. Its 12-GiB compile cap,
16-GiB audit cap, and 7-GiB memory reserve agree with the documented conservative
Main replay configuration. They are sequential job limits, not permission to
run concurrent proofs or evidence of measured peak usage for this closure.
The documented root compiler-slot coordination, fresh resource check, actual
`coqdep` comparison, durable receipts, recursive kernel check, and unsafe
assumption audit remain required. The command was inspected, not executed.

| Prepared artifact | SHA256 |
| --- | --- |
| `worker-stop-linux-dependencies-v1.json` | `11d19b8d8725b12a2929038702e70f7ac5c4660924303b3c6036c6ea486da1ee` |
| `worker-stop-linux-source-pins-v1.json` | `4b76ad9407bfcf826c04e686061175d30a09cac15dd7d13047137d98e07c84d8` |
| `main-linux-source-pins-v1.json` | `08eadf3263d436e92bb35d43e1f7b18ea504175d75c4e324188f406818aade44` |
| `worker-stop-source-review-v1.md` | `82a11052a10e3012c42dc716f798a5910db685eb994741ba2b9339cf8c72a54b` |
| `rocq_dependencies.py` | `e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c` |
