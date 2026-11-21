(** Actor-selected queue instructions contain only that actor's actual
    invocation, resumption or mutex operation. Shared-state stutters may
    use the existing caller step, but arbitrary environmental reference
    operations are not actor commands. Physical ticks are scheduled apart. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerDeferredCallerState SourceSchedulerDeferredCallerSteps
 SourceSchedulerCountReadCaller SourceSchedulerTreeModifyCaller SourceSchedulerCountModifyCaller SourceSchedulerDeferredLockCaller
 SourceSchedulerDeferredTailCaller SourceSchedulerDeferredActions SourceSchedulerRawDeferredState SourceSchedulerRawDeferredEntry
 SourceSchedulerRoutedState SourceSchedulerMutex SourceSchedulerDeferredLock SourceDeferredConcurrentRefs SourceDeferredStageCallbacks
 SourceTypedRefHistory SourceDeferredRefCalls SourceTreeCore SourceDeferredCallerProgram.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorCommands.
Section Payload.
Context(V:Type)(who:nat).
Inductive Step hash base gate ds jobs:SourceSchedulerDeferredCallerState.State V->SourceSchedulerDeferredCallerState.State V->Prop:=
 |pure:forall s out,SourceSchedulerDeferredCallerSteps.Step V who hash base gate ds jobs s out->
   SourceSchedulerDeferredCallerState.shared V out=SourceSchedulerDeferredCallerState.shared V s->Step hash base gate ds jobs s out
 |read:forall s next raw,SourceSchedulerCountReadCaller.control V s=SourceSchedulerCountReadCaller.Running(SourceDeferredCallerProgram.ReadCount next)->
   SourceTypedRefHistory.invoke nat unit who SourceTypedRefHistory.Get(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V(SourceSchedulerCountReadCaller.shared V s)))=Some raw->
   Step hash base gate ds jobs(SourceSchedulerDeferredCallerState.Reading V s)(SourceSchedulerDeferredCallerState.Reading V(SourceSchedulerCountReadCaller.invoked V(SourceSchedulerCountReadCaller.shared V s)raw next))
 |insert:forall s records next raw,SourceSchedulerTreeModifyCaller.control V s=SourceSchedulerTreeModifyCaller.Running(SourceDeferredCallerProgram.Insert records next)->
   SourceDeferredStageCallbacks.tree_permit(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V(SourceSchedulerTreeModifyCaller.shared V s)))=Some(who,SourceSchedulerTreeModifyCaller.insert_callback records)->
   SourceTypedRefHistory.invoke SourceTreeCore.Tree SourceDeferredRefCalls.Reply who(SourceTypedRefHistory.ModifyGet(SourceSchedulerTreeModifyCaller.insert_callback records))(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V(SourceSchedulerTreeModifyCaller.shared V s)))=Some raw->
   Step hash base gate ds jobs(SourceSchedulerDeferredCallerState.Tree V s)(SourceSchedulerDeferredCallerState.Tree V(SourceSchedulerTreeModifyCaller.invoked V(SourceSchedulerTreeModifyCaller.shared V s)raw(SourceSchedulerTreeModifyCaller.InsertPending records next)))
 |remove:forall s next raw,SourceSchedulerTreeModifyCaller.control V s=SourceSchedulerTreeModifyCaller.Running(SourceDeferredCallerProgram.Remove next)->
   SourceDeferredStageCallbacks.tree_permit(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V(SourceSchedulerTreeModifyCaller.shared V s)))=Some(who,SourceDeferredRefCalls.popTree)->
   SourceTypedRefHistory.invoke SourceTreeCore.Tree SourceDeferredRefCalls.Reply who(SourceTypedRefHistory.ModifyGet SourceDeferredRefCalls.popTree)(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V(SourceSchedulerTreeModifyCaller.shared V s)))=Some raw->
   Step hash base gate ds jobs(SourceSchedulerDeferredCallerState.Tree V s)(SourceSchedulerDeferredCallerState.Tree V(SourceSchedulerTreeModifyCaller.invoked V(SourceSchedulerTreeModifyCaller.shared V s)raw(SourceSchedulerTreeModifyCaller.RemovePending next)))
 |count:forall s op next raw,SourceSchedulerCountModifyCaller.control V s=SourceSchedulerCountModifyCaller.Running(SourceSchedulerCountModifyCaller.program op next)->
   SourceDeferredStageCallbacks.count_permit(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V(SourceSchedulerCountModifyCaller.shared V s)))=Some(who,SourceSchedulerCountModifyCaller.callback op)->
   SourceTypedRefHistory.invoke nat unit who(SourceTypedRefHistory.ModifyGet(SourceSchedulerCountModifyCaller.callback op))(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V(SourceSchedulerCountModifyCaller.shared V s)))=Some raw->
   Step hash base gate ds jobs(SourceSchedulerDeferredCallerState.Counting V s)(SourceSchedulerDeferredCallerState.Counting V(SourceSchedulerCountModifyCaller.invoked V(SourceSchedulerCountModifyCaller.shared V s)raw(SourceSchedulerCountModifyCaller.Pending op next)))
 |request:forall s next mutex,SourceSchedulerDeferredLockCaller.control V s=SourceSchedulerDeferredLockCaller.Running(SourceDeferredCallerProgram.Lock next)->
   SourceSchedulerMutex.begin who(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V(SourceSchedulerDeferredLockCaller.shared V s))))=Some mutex->
   Step hash base gate ds jobs(SourceSchedulerDeferredCallerState.Locking V s)(SourceSchedulerDeferredCallerState.Locking V(SourceSchedulerDeferredLockCaller.mkState V(SourceSchedulerDeferredActions.sync V(SourceSchedulerDeferredLockCaller.shared V s)mutex)(SourceSchedulerDeferredLockCaller.Waiting next)))
 |acquire:forall s next mutex,SourceSchedulerDeferredLockCaller.control V s=SourceSchedulerDeferredLockCaller.Waiting next->
   SourceSchedulerMutex.acquire who(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V(SourceSchedulerDeferredLockCaller.shared V s))))=Some mutex->
   Step hash base gate ds jobs(SourceSchedulerDeferredCallerState.Locking V s)(SourceSchedulerDeferredCallerState.Locking V(SourceSchedulerDeferredLockCaller.mkState V(SourceSchedulerDeferredActions.sync V(SourceSchedulerDeferredLockCaller.shared V s)mutex)(SourceSchedulerDeferredLockCaller.Running next)))
 |tail:forall s program event out next,SourceSchedulerDeferredTailCaller.Step V who s program event out next->
   Step hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s program)(SourceSchedulerDeferredCallerState.Ready V out next)
 |enqueue_setup:forall s kept records next out,SourceSchedulerRawDeferredState.transaction V s=None->
   SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))=Some who->
   SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V s)who=kept++records->SourceSchedulerRawDeferredEntry.enqueue V who kept records s=Some out->
   Step hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Insert records next))(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Insert records next))
 |pop_setup:forall s next out,SourceSchedulerRawDeferredState.transaction V s=None->
   SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))=Some who->SourceSchedulerRawDeferredEntry.pop V who s=Some out->
   Step hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Remove next))(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Remove next)).
Theorem projection hash base gate ds jobs s out:Step hash base gate ds jobs s out->SourceSchedulerDeferredCallerSteps.Step V who hash base gate ds jobs s out.
Proof.
 intro Run;destruct Run.
 - exact H.
 - apply SourceSchedulerDeferredCallerSteps.read;eapply SourceSchedulerCountReadCaller.call;eassumption.
 - apply SourceSchedulerDeferredCallerSteps.tree;eapply SourceSchedulerTreeModifyCaller.insert_call;eassumption.
 - apply SourceSchedulerDeferredCallerSteps.tree;eapply SourceSchedulerTreeModifyCaller.remove_call;eassumption.
 - apply SourceSchedulerDeferredCallerSteps.count;eapply SourceSchedulerCountModifyCaller.call;eassumption.
 - apply SourceSchedulerDeferredCallerSteps.lock;eapply SourceSchedulerDeferredLockCaller.call;eassumption.
 - apply SourceSchedulerDeferredCallerSteps.lock;eapply SourceSchedulerDeferredLockCaller.acquire;eassumption.
 - eapply SourceSchedulerDeferredCallerSteps.tail;eassumption.
 - eapply SourceSchedulerDeferredCallerSteps.enqueue_setup;eassumption.
 - eapply SourceSchedulerDeferredCallerSteps.pop_setup;eassumption.
Qed.
End Payload.
End SourceSchedulerQueueActorCommands.
Print Assumptions SourceSchedulerQueueActorCommands.projection.
