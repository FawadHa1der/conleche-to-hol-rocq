# Bounded stopWorkers suffix — source draft scope V1

Four additive modules contain 76 proposed proof scripts. They are source-reviewed drafts, not compiled or kernel-accepted proofs. No actual proof tools, coqdep, locks, native artifacts or active Main evidence were used. All earlier sources and plans were left untouched by this work. `full_port_complete=false`.

| Module | Proof scripts | Bounded result |
| --- | ---: | --- |
| `SourceParallelRefinedMainQueueInvariant` | 21 | Physical Core plus nonzero TaskFit and a separate main Returned/Free–Acquiring–Protected classification; generalized selected-reader facts and all16 frozen worker cases. |
| `SourceParallelRefinedStopWorkerFrames` | 16 | Nonzero Get/Available classification, main thread frames, actual Get value preservation, and exact blocked/successful Swap-true facts. |
| `SourceParallelWorkerStopSuffix` | 13 | One common runtime/task table, immutable prefix metadata and explicit seven-PC suffix; actual main invoke/tick/request/acquire/unlock/notifyAll rules plus one exact frozen nonzero worker step. Actual reference history/observations and immutable data frames. |
| `SourceParallelWorkerStopSuffixInvariant` | 26 | Full generalized preservation for all suffix cases, proper phase-qualified old G/S projections, actual whole-waiter notification updates, fit embedding from actual old W/R histories, and a Valid-guarded extended-runtime projection. |

Main actor 0 remains absent from the worker task table. Its queue local is always Returned, while its mutex phase may be Acquiring or Protected Held. Its pending stop operation is exactly WaitingSwap true; worker Get fits are never reused as a Swap fit. Nonzero worker OtherProtocol is derived using MainReturned, exact physical ownership and uniqueness. The actual acquisition derives inactivity/no transaction; no unowned-state or progress premise replaces it.

The successful swap derives its physical true cell and retained old reply from the actual tick. Logical Good true is preserved afterward through authorized Gets; a Get can temporarily hold the cell, and historical false replies remain historical false replies. No current-value conclusion is taken from a stale reply. Each interleaving is one of the frozen sixteen worker rules with its original source-PC and actual primitive guards, not an arbitrary foreign callback.

Old whole queue validity is recovered only for Free main phases. Old whole stop validity is recovered only when main is Available. Both apply at NotifyAll, where the already-reviewed transport maps every Sleeping task to Reacquiring and preserves all task identities/arguments and separate resources. The new rule does not grant mutex ownership or prove that sleepers never appear in future states.

`entry_fit` and `initialized_entry_fit` construct a logical suffix-entry fit. They are **not execution edges from commit, catch, report, spawn, or the old worker machine**. The real call-site readiness and placement remain open. `Site` and `resolveAll` are retained data; future actual entry must enforce the exceptional branch's cleanup=true and the normal branch's result-selected flag. `Next` is only the boundary before optional promise cleanup/return, with no cleanup or join transition.

The source projection targets `HE.Step/Trace`, which includes the explicitly modeled held-reader entry. It does not turn the old false-entry gap into an old `C.Step` or old worker recurrence. The final projection derives main idle-release authorization from the new Valid predicate; it does not assume old all-actor invariants while main is Held/Acquiring/Swap-pending.

The physical queue helper was authored by `queue_count_peer` and independently read by the parent; the other three modules were authored by the parent and independently read by that peer. The peer identified a proof-normalization fragility in `lift_valid`; its two tactic lines were normalized before freezing, with no statement/definition changes. Ordinary elaboration remains required.

The full additive dependency map is deliberately deferred: root paused final map freezing while preserving and repairing the separate failed Main prerequisite generation. This draft snapshot pins only these four source files, all76 statement headers, the approved design, direct source dependencies and source reviews. It makes no completed-map or build claim. A later complete map must use the exact root-approved versioned prerequisite source plan and preserve its historical lineage.

Still open: actual source entry and cleanup, other installer/release/defer providers, enlarged global source correspondence, exact legacy PopRunning residuals, original Future/origin integration, termination/fairness, full worker recurrence, native synchronization identity and final port acceptance. No completed-call constructor, endpoint-equivalence premise, new axiom/admission or functional extensionality was introduced.
