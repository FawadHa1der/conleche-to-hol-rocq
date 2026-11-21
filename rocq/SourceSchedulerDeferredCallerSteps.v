(** Literal queue-call dispatch, primitive execution and resumption.
    Pure transaction setup reserves ownership immediately before the
    source tree instruction; it adds no reference invocation. Worker and
    commit loops supply the release-buffer layout at that interface. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerDeferredCallerState SourceDeferredCallerProgram
 SourceSchedulerRawDeferredState SourceSchedulerRawDeferredEntry SourceSchedulerRoutedState
 SourceSchedulerCountReadCaller SourceSchedulerTreeModifyCaller SourceSchedulerCountModifyCaller
 SourceSchedulerDeferredLockCaller SourceSchedulerDeferredTailCaller SourceSchedulerMutex SourceSchedulerDeferredLock SourceDeferredConcurrentRefs.
Unset Implicit Arguments.
Module SourceSchedulerDeferredCallerSteps.
Section Payload.
Context(V:Type)(who:nat).
Inductive Step hash base gate ds jobs:SourceSchedulerDeferredCallerState.State V->SourceSchedulerDeferredCallerState.State V->Prop:=
 |read_start:forall s next,Step hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.ReadCount next))(SourceSchedulerDeferredCallerState.Reading V(SourceSchedulerCountReadCaller.mkState V s(SourceSchedulerCountReadCaller.Running(SourceDeferredCallerProgram.ReadCount next))))
 |insert_start:forall s records next,Step hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Insert records next))(SourceSchedulerDeferredCallerState.Tree V(SourceSchedulerTreeModifyCaller.mkState V s(SourceSchedulerTreeModifyCaller.Running(SourceDeferredCallerProgram.Insert records next))))
 |remove_start:forall s next,Step hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Remove next))(SourceSchedulerDeferredCallerState.Tree V(SourceSchedulerTreeModifyCaller.mkState V s(SourceSchedulerTreeModifyCaller.Running(SourceDeferredCallerProgram.Remove next))))
 |count_start:forall s op next,Step hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceSchedulerCountModifyCaller.program op next))(SourceSchedulerDeferredCallerState.Counting V(SourceSchedulerCountModifyCaller.mkState V s(SourceSchedulerCountModifyCaller.Running(SourceSchedulerCountModifyCaller.program op next))))
 |lock_start:forall s next,Step hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Lock next))(SourceSchedulerDeferredCallerState.Locking V(SourceSchedulerDeferredLockCaller.mkState V s(SourceSchedulerDeferredLockCaller.Running(SourceDeferredCallerProgram.Lock next))))
 |read_done:forall s program,SourceSchedulerCountReadCaller.control V s=SourceSchedulerCountReadCaller.Running program->Step hash base gate ds jobs(SourceSchedulerDeferredCallerState.Reading V s)(SourceSchedulerDeferredCallerState.Ready V(SourceSchedulerCountReadCaller.shared V s)program)
 |tree_done:forall s program,SourceSchedulerTreeModifyCaller.control V s=SourceSchedulerTreeModifyCaller.Running program->Step hash base gate ds jobs(SourceSchedulerDeferredCallerState.Tree V s)(SourceSchedulerDeferredCallerState.Ready V(SourceSchedulerTreeModifyCaller.shared V s)program)
 |count_done:forall s program,SourceSchedulerCountModifyCaller.control V s=SourceSchedulerCountModifyCaller.Running program->Step hash base gate ds jobs(SourceSchedulerDeferredCallerState.Counting V s)(SourceSchedulerDeferredCallerState.Ready V(SourceSchedulerCountModifyCaller.shared V s)program)
 |lock_done:forall s program,SourceSchedulerDeferredLockCaller.control V s=SourceSchedulerDeferredLockCaller.Running program->Step hash base gate ds jobs(SourceSchedulerDeferredCallerState.Locking V s)(SourceSchedulerDeferredCallerState.Ready V(SourceSchedulerDeferredLockCaller.shared V s)program)
 |read:forall s out,SourceSchedulerCountReadCaller.Step V who hash base gate ds jobs s out->Step hash base gate ds jobs(SourceSchedulerDeferredCallerState.Reading V s)(SourceSchedulerDeferredCallerState.Reading V out)
 |tree:forall s out,SourceSchedulerTreeModifyCaller.Step V who hash base gate ds jobs s out->Step hash base gate ds jobs(SourceSchedulerDeferredCallerState.Tree V s)(SourceSchedulerDeferredCallerState.Tree V out)
 |count:forall s out,SourceSchedulerCountModifyCaller.Step V who hash base gate ds jobs s out->Step hash base gate ds jobs(SourceSchedulerDeferredCallerState.Counting V s)(SourceSchedulerDeferredCallerState.Counting V out)
 |lock:forall s out,SourceSchedulerDeferredLockCaller.Step V who hash base gate ds jobs s out->Step hash base gate ds jobs(SourceSchedulerDeferredCallerState.Locking V s)(SourceSchedulerDeferredCallerState.Locking V out)
 |tail:forall s program event out next,SourceSchedulerDeferredTailCaller.Step V who s program event out next->Step hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s program)(SourceSchedulerDeferredCallerState.Ready V out next)
 |enqueue_setup:forall s kept records next out,SourceSchedulerRawDeferredState.transaction V s=None->SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))=Some who->
   SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V s)who=kept++records->SourceSchedulerRawDeferredEntry.enqueue V who kept records s=Some out->
   Step hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Insert records next))(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Insert records next))
 |pop_setup:forall s next out,SourceSchedulerRawDeferredState.transaction V s=None->SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))=Some who->SourceSchedulerRawDeferredEntry.pop V who s=Some out->
   Step hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Remove next))(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Remove next)).
End Payload.
End SourceSchedulerDeferredCallerSteps.
