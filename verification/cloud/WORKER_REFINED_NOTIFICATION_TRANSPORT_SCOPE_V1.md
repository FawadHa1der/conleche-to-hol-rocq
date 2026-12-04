# Refined notification transport — source scope V1

This package implements only the eight transport interfaces authorized by the frozen notification design. Both new modules are uncompiled source proposals; ordinary Rocq elaboration, actual dependency analysis, recursive kernel checking and assumption auditing remain pending. No new execution rule is introduced. `ready=false`, `proof_acceptance=false`, and `full_port_complete=false`.

`SourceSchedulerQueueActorNotificationTransport.v` supplies 22 proof scripts. It rebases every queue caller across an actual physical wake or notifyAll using the existing shared-state validity, unchanged tree/count reference phases, and preservation of **all** Acquiring threads. It requires neither a selected Returned actor nor global ambient validity. It preserves queue validity/quietness, tree-only access, finite mutex support and concrete routing/reference/control/transaction fields. Its raw primitive projection is explicitly physical; the ignored actor argument in the existing NotifyAll helper does not authorize main actor 0 or any source provider.

`SourceParallelRefinedNotificationTransport.v` supplies 30 proof scripts, including these eight public interfaces:

| Interface | Derived result |
| --- | --- |
| `sleeping_iff` | Under the unchanged queue/count invariant, a physical Sleeping actor is exactly an authoritative Idle Sleeping task. Every other task case is excluded; ordinary callers use `MP.not_sleeping`. |
| `wake_one_tasks` | An actual `M.wake` identifies the existing sleeping task and changes it to Reacquiring with the same origin, timing and cursor range; every other task and mutex ownership remain unchanged. |
| `wake_all_tasks` | Every sleeping task is updated, every nonsleeping task is retained, and both task and physical views contain no Sleeping actor at that instant. Ownership is unchanged. |
| `wake_one_invariant` | The old queue/count invariant holds after the exact physical wake plus matching task update. |
| `wake_all_invariant` | The old queue/count invariant holds after simultaneous physical/table updates for all sleepers. |
| `notification_frames` | Nineteen concrete setter equations preserve queue locals, routing/records, tree/count references, queue/active/transaction fields, outer stop reference, **separate commit mutex and commit-wait reference**, promises, installer workers, pending map, live/self/counters, origin ledger, drain and main PC. |
| `stop_fit_transport` | The old stop classifier is preserved because Sleeping and Reacquiring are both nonpending and the whole outer reference is unchanged. The arbitrary mutex argument of this stop-only theorem makes no queue-validity or physical-execution claim. |
| `finite_notification_choice` | Existing finite mutex support constructs an actual wake and its matched task/invariant result, or proves there are no sleepers. The empty branch proves pointwise task/thread identity; it consumes no source instruction. |

The nonsleeping cases use the existing concrete `G.ActorFrame` and `G.task_frame`; exceptional held readers retain their actual queue local, ownership/inactivity, count coherence and retained reply, and the separate false stop reply. Sleeping/Reacquiring cases require no new current-count assumption. No functional extensionality is used: task identities and empty-case equality are pointwise.

The eight interfaces introduce no stronger initialized or completed-call premise. All older definitions and the complete 1730-worker and 628-promotion maps remain unchanged. A new provisional 1732-module source map adds only these two modules; it is not an actual build result.

Source review is split by authorship: `/root/obligation_audit/queue_count_peer` wrote the physical helper, independently read by `/root/obligation_audit`; the parent wrote the refined table module, independently read by that peer. The frozen package retains the exact source/statement/upstream/design anchors and separate reviews.

Still open: source-selected release/defer/stop notification providers; actor-0 main queue and Swap-true classifications; actual spawn/commit/catch/report/install entry paths; exact legacy PopRunning residuals; the existing held-entry versus old `C.Step` gap; global preservation for an enlarged provider machine; wait return, fairness, whole-worker recurrence, native condition-variable identity and final correspondence. Immediate absence of sleepers after notifyAll is not a theorem about all future states. Neither module claims `R.Step`/`W.Step`, source provider reachability, a fresh reply/current-value correlation, an initialized notification path, or a completed worker.

Validation performed for this package is source-only: lexical forbidden-command checks, delimiter checks, declaration hashes, complete import/source-map comparison, and before/after hashes of preserved inputs. No proof process, coqdep, kernel, lock, native job, or active Main artifact was used.
