(** Reachability plus the actual successful mutex acquisition suffices
    to enter and invoke the source insert/remove caller. All writer,
    inactivity and tree-reference availability facts are derived. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerDeferredEntryCalls SourceSchedulerDeferredLockedEntry
 SourceSchedulerDeferredActions SourceSchedulerRawDeferredState SourceSchedulerRawDeferredEntry
 SourceSchedulerRawDeferredExecution SourceSchedulerRoutedState SourceDeferredConcurrentRefs
 SourceSchedulerMutex SourceSchedulerDeferredLock SourceSchedulerDeferredCallerExecution
 SourceSchedulerDeferredCallerState SourceSchedulerTreeModifyCaller SourceDeferredCallerProgram.
Unset Implicit Arguments.
Module SourceSchedulerAcquiredTreeCalls.
Section Payload.
Context(V:Type)(who:nat).
Theorem enqueue hash base gate ds jobs s mutex kept records next:
 SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs(SourceSchedulerRawDeferredState.initial V hash base gate ds jobs)s->
 SourceSchedulerMutex.acquire who(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))=Some mutex->
 SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V s)who=kept++records->exists setup raw,
 SourceSchedulerRawDeferredEntry.enqueue V who kept records(SourceSchedulerDeferredActions.sync V s mutex)=Some setup /\ SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs setup /\
 SourceSchedulerDeferredCallerExecution.Runs V who hash base gate ds jobs
 (SourceSchedulerDeferredCallerState.Ready V(SourceSchedulerDeferredActions.sync V s mutex)(SourceDeferredCallerProgram.Insert records next))
 (SourceSchedulerDeferredCallerState.Tree V(SourceSchedulerTreeModifyCaller.invoked V setup raw(SourceSchedulerTreeModifyCaller.InsertPending records next))).
Proof.
 intros History Acquire Layout.
 pose proof(SourceSchedulerRawDeferredExecution.preserved V hash base gate ds jobs _ _ History(SourceSchedulerRawDeferredState.initialized V hash base gate ds jobs))as Valid.
 eapply SourceSchedulerDeferredEntryCalls.enqueue.
 - eapply SourceSchedulerDeferredActions.acquired;[exact Valid|exact Acquire].
 - exact(SourceSchedulerDeferredEntryCalls.reachable V hash base gate ds jobs s History).
 - exact(SourceSchedulerDeferredLockedEntry.idle V hash base gate ds jobs s who mutex Valid Acquire).
 - exact(SourceSchedulerDeferredLockedEntry.acquire_owner who _ mutex Acquire).
 - exact Layout.
Qed.
Theorem pop hash base gate ds jobs s mutex next:
 SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs(SourceSchedulerRawDeferredState.initial V hash base gate ds jobs)s->
 SourceSchedulerMutex.acquire who(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))=Some mutex->exists setup raw,
 SourceSchedulerRawDeferredEntry.pop V who(SourceSchedulerDeferredActions.sync V s mutex)=Some setup /\ SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs setup /\
 SourceSchedulerDeferredCallerExecution.Runs V who hash base gate ds jobs
 (SourceSchedulerDeferredCallerState.Ready V(SourceSchedulerDeferredActions.sync V s mutex)(SourceDeferredCallerProgram.Remove next))
 (SourceSchedulerDeferredCallerState.Tree V(SourceSchedulerTreeModifyCaller.invoked V setup raw(SourceSchedulerTreeModifyCaller.RemovePending next))).
Proof.
 intros History Acquire.
 pose proof(SourceSchedulerRawDeferredExecution.preserved V hash base gate ds jobs _ _ History(SourceSchedulerRawDeferredState.initialized V hash base gate ds jobs))as Valid.
 eapply SourceSchedulerDeferredEntryCalls.pop.
 - eapply SourceSchedulerDeferredActions.acquired;[exact Valid|exact Acquire].
 - exact(SourceSchedulerDeferredEntryCalls.reachable V hash base gate ds jobs s History).
 - exact(SourceSchedulerDeferredLockedEntry.idle V hash base gate ds jobs s who mutex Valid Acquire).
 - exact(SourceSchedulerDeferredLockedEntry.acquire_owner who _ mutex Acquire).
Qed.
End Payload.
End SourceSchedulerAcquiredTreeCalls.
Print Assumptions SourceSchedulerAcquiredTreeCalls.enqueue.
Print Assumptions SourceSchedulerAcquiredTreeCalls.pop.
