# Recurrent stop read: source-only scope

`SourceParallelWorkerRecurrentStopPhases.v` connects the existing wait-resume
`StopAgain` boundary to the next physical stop read. The upstream anchor is
`ConLeche/Driver/ParInstall.lean`, commit
`e3fd221f1e43826653e210ff725fb2cc3e0d93f0`, file SHA256
`81cb17cb6680554b59f3b95d4ef2865814f32d7d714178612caa8d0a4d6df787`.
Line 565 recurs after the line 564 unlock; line 552 freshly reads `sc.stop`.
The local `lo hi` pair is preserved across this interval. A true reply returns
`(none, lo, hi)` and a false reply reaches the line 553 pop boundary.

The new overlay embeds only `WaitResume.StopAgain` on the identical combined
`W.State`. It invokes `H.Get`, executes actual typed-reference ticks, and
branches on their newly retained reply. Existing `G.complete` constructs at
most five ticks. Including invocation and the local branch gives at most seven
new overlay steps. The invocation/ticks erase to stuttering literal control;
only the branch emits `NC.ReadStop answer`, reaching `NC.Returned None` or
`NC.Pop`. Each physical operation projects to the existing `C.stopping`
semantics. `actual_call` lifts the full actual read into the common runtime.

`prior_call_resources` derives protocol validity through `G.actual` and
`H.trace`; availability follows from that real call's retained reply. The
concrete count/decision setters and `resume_reference` preserve the stop
reference. `after_zero_resume` uses those frames to supply the new read's
resources. The earlier reply does not determine the new answer. Existing Get
progress can finish a foreign held writer before the reader, and the theorem
does not equate the returned answer with the invocation value or any later
shared state.

`initialized_after_wait` starts from an actual initialized `W.Runs` prefix at
the existing `WaitBoundary`. It constructs the ordered mutex/stop interval
with `E.initialized_ordered` and constructs the held-count history with
`D.complete_decision`. Its false-stop, zero-count case derives the sleeping
resources. An actual finite `Z.Runs` notification/reacquire/unlock path is an
explicit premise, preserving the existing conditional wake/acquisition scope.
The conclusion constructs the subsequent fresh Get and branch; a completed
recursive `nextReady` execution is not a premise. The seven-step bound applies
only to this new read interval, not to notifications or the entire worker.

The physical scheduler, mutex, count reference, caller, worker table, origins,
drain, main control, live state and statistics are framed. The original outer
worker PC remains `W.WaitBoundary`: the old `W.Step` has no worker transition
out of that boundary. No `W.Step`/`W.Runs` recurrence, foreign outer-PC
authorization, pop execution, full recursive completion, fairness or native
condition-variable implementation is claimed. The true inner locked-stop
branch, nonzero-count unlock path and full outer worker-control realization
remain distinct obligations.

The complete 1724-module source map adds exactly this one module to the frozen
1723-module map. Every old source/import/pin row and the separate queued 628
package remain unchanged. This is an uncompiled source candidate; real
compilation, recursive kernel audit and independent source review are still
required. `proof_acceptance=false` and `full_port_complete=false`.
