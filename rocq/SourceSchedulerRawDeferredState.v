(** A paired scheduler/raw-reference state. The routing queue is an
    ownership projection: its ghost transaction result can precede the
    physical writes while the caller holds the mutex. The stored stage
    trace relates that result to every interleaved raw operation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerRoutedState SourceDeferredConcurrentRefs
 SourceDeferredTransactionView SourceDeferredCriticalStages SourceSchedulerDeferredLock SourceTreeCore.
Unset Implicit Arguments.
Module SourceSchedulerRawDeferredState.
Record Transaction:=mkTransaction{owner:nat;action:SourceDeferredTransactionView.Action;prior:SourceTreeCore.Tree}.
Section Payload.
Context(V:Type).
Record State:=mkState{routing:SourceSchedulerRoutedState.State V;raw:SourceDeferredConcurrentRefs.State;transaction:option Transaction}.
Definition initial hash base gate ds jobs:=mkState(SourceSchedulerRoutedState.initial V hash base gate ds jobs)SourceDeferredConcurrentRefs.initial None.
Definition Related s:=match transaction s with
 |None=>SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control(raw s))=None /\ SourceSchedulerRoutedState.tree V(routing s)=SourceDeferredCriticalStages.tree(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control(raw s)))
 |Some tx=>SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control(raw s))=Some(owner tx) /\
   SourceDeferredCriticalStages.Runs(SourceDeferredTransactionView.start(action tx)(prior tx))(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control(raw s))) /\
   SourceSchedulerRoutedState.tree V(routing s)=SourceDeferredCriticalStages.tree(SourceDeferredTransactionView.result(action tx)(prior tx)) /\
   incl(SourceTreeCore.keys(prior tx))(SourceSchedulerRoutedState.queued V(routing s)) end.
Definition Valid hash base gate ds jobs s:=SourceSchedulerRoutedState.Valid V hash base gate ds jobs(routing s) /\ SourceDeferredConcurrentRefs.Valid(raw s) /\ Related s.
Theorem initialized hash base gate ds jobs:Valid hash base gate ds jobs(initial hash base gate ds jobs).
Proof. split;[apply SourceSchedulerRoutedState.initialized|split;[apply SourceDeferredConcurrentRefs.initialized|split;reflexivity]]. Qed.
End Payload.
End SourceSchedulerRawDeferredState.
Print Assumptions SourceSchedulerRawDeferredState.initialized.
