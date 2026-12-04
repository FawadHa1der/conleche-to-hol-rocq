# Seven-target physical projection scope

This source-only audit records a limit on any eventual bounded acceptance of
the frozen seven-target, 1722-module Main package. No active build evidence was
read and no source was changed. Kernel validity does not supply a missing
correspondence theorem.

`SourceParallelWorkerWaitEntryPhases.branch s false` replaces the selected
queue actor's returned residual with `IdleRead.enter ...`, namely a
`Ready (ReadCount ...)` residual. It preserves the raw shared references and
outer worker fields, but changes the nested caller's queue-local control.
Therefore it is not a common-caller stutter. The ordinary ambient queue entry
requires the caller's mutex mode to be `Free`; this new entry occurs while the
same selected worker is `Held`. The seven-target sources do not prove that
this branch is a `C.Step`, nor that every `E.Step`/`E.Runs` or combined
`F.Step`/`F.Runs` projects to a common-caller trace.

The precise existing projection statements remain appropriately bounded:

| Module | Physical or caller statement | Exact boundary |
| --- | --- | --- |
| `SourceParallelWorkerStopAvailability` | `projection`, `history`, `selected_tick`, `ticks`, `selected_complete` | Old `W.Step`/`W.Runs` only. `selected_complete` starts at actual old `W.StopBegin`; its real stop invocation, holder ticks and branch have old worker-PC authorization. It does not restart old `WaitBoundary`. |
| `SourceParallelWorkerQueueMutexAvailability` | `record_frame`, `cursor_frame`, `pop_primitive`, `protocol_step`, `tracked_step` | Frames and availability/protocol preservation for the old worker prefix and concrete record/cursor/pop operations. No held-read entry or whole new interval projection is asserted. |
| `SourceSchedulerQueueActorHeldReadPhases` | `actual`, `projection` | Every `L.Step` and `L.Runs` projects to queue execution **after** the read residual has been installed. `entered`/`acquired_entry` establish the invariant at the explicit `enter` state; they are not execution steps from the preceding returned local. |
| `SourceParallelWorkerWaitEntryPhases` | `idle_physical`, `stop_physical` | Individual actual idle-mutex and typed-reference operations project to `C.Step`. Neither theorem covers `reply`/`branch false`. `initialized_ordered` produces an `E.Runs` and the count-entry invariant, not a `C.Trace`. |
| `SourceParallelWorkerHeldCountContinuation` | `read_actual`, `read_caller`, `complete` | `read_actual` and `read_caller` quantify only over `ReadStep`, not the `outer` constructor of combined `Step`. `complete` assumes the already-entered `Reading ReadyRead` invariant and returns physical queue execution for that read body. `outer_history` and `initialized_count` produce overlay runs only. |
| `SourceSchedulerQueueActorHeldReadValue` | `coherent_history`, `value_history`, `returned_current` | Value coherence is derived from actual `L.Runs` beginning at the already-entered `ReadyRead` state. No entry/caller projection is asserted. This is current staged-count equality for the specified protected history, not an arbitrary later-cell equality. |
| `SourceParallelWorkerCountDecision` | `ambient`, `caller` | One actual `Wait` or `Release` operation from `Resources` at `DoneRead`. `complete_decision` assumes the entered `ReadyRead` invariant; `initialized_decision` composes overlay history with the one final primitive, without claiming whole-prefix `C.Step` composition. |

The established distinction is consistent with older explicit interfaces.
`SourceSchedulerControlledLockedRead.Call` starts its selected body at
`enter who before`; its own source comment says that admitting this entry in
the common runtime remains separate. `SourceParallelRuntimeReadMachine` adds
an explicit `locked_read` transition for a complete actual locked-read call
and proves resource preservation. That extended relation is not a proof that
the entry is an old `C.Step`, and a source-selected integration theorem for the
seven-target overlay has not been supplied here.

Any bounded acceptance record must say: actual ordered reference/mutex
operations; constructive overlay stop/count scheduling and protected count
value; physical/caller projection for the individual declared primitives and
the already-entered read body. It must exclude whole `Entry/Runs` to
`C.Step`/caller-trace composition, full old worker recurrence, arbitrary foreign
outer-PC authorization and native condition-variable identity.

A refined machine must derive a real control-entry rule from the selected
worker's locked false-stop phase, actual retained false reply, returned queue
local, mutex ownership and absence of a transaction. It must preserve the
shared physical state and pending-record ownership while updating the actual
queue-local residual. That rule requires an explicit extended operational
semantics and a projection proof; relabeling it as a stutter would be unsound.
No existing invariant or transition is weakened by this audit.
