# Selected worker wait continuation: source-only candidate

`SourceParallelWorkerWaitResumePhases.v` adds a separate phase machine after
`SourceParallelWorkerCountDecision` without changing the seven active Main
targets, their sources, or old `W.WorkerPC`/`W.Step`.

The pinned standalone con-leche `ParInstall.lean` lines 561–565 perform the
locked stop/count test, condition wait when appropriate, mutex unlock, and a
recursive `nextReady`. The candidate covers only the modeled continuation
after a zero count has entered the atomic wait:

- `zero_decision_step` uses the existing held-read resources and retained
  stop=false/count=0 replies to produce the existing concrete decision step
  and derive `Sleeping` resources for its exact runtime.
- `wake_one` carries the actual `M.wake` result and a returned notifying
  queue control. `wake_all` performs the actual `M.notify_all` and requires
  the selected thread to be sleeping. These are explicit ambient notice
  events; their outer notifying worker/program placement is not proved.
- `reacquire` carries a successful actual `M.acquire` result. This is the
  modeled wait return and produces the separate `WaitReturned` phase.
  Transaction absence is derived from the existing scheduler invariant and
  acquisition result. No owner=None, final store or completed-wait oracle
  is an input to `resume`.
- `unlock_enabled` derives the following actual `M.unlock` result. The
  resulting `StopAgain` means the next stop-test boundary, not an executed
  stop read or completed recursive call.

Every step preserves scheduler validity, quiet references, foreign active
queue protocols and the returned selected queue control. Each step projects
to an existing ambient scheduler primitive and an actual common caller step.
The literal nextReady control projection has exactly `Woken`, `Acquired`,
`Unlocked` in that order. Count references, stop reference, original worker
tasks/origins, drain/Main control and other outer fields are framed by these
mutex-only steps. No stale retained count is asserted equal to current count
after an arbitrary waiting interval.

The resource-preservation and resume statements apply at the supplied
runtime; acquisition is conditional on its real primitive result. They do
not establish fairness, a guaranteed notification, progress under a foreign
owner, arbitrary foreign outer-PC scheduling, native condition-variable
refinement, equality with an arbitrary mixed-driver trace, or whole-worker
termination. No claim is made that the old worker phase table already stores
these new PCs. Notification and reacquisition intervening with arbitrary
external scheduler activity still need a separately justified outer history.

The complete new map is the exact seven-target map plus this new target.
All existing source rows must match byte for byte. Source dependency parsing
is provisional until real `coqdep`, compilation and recursive kernel review.
This is an uncompiled source candidate; `proof_acceptance=false` and
`full_port_complete=false`.
