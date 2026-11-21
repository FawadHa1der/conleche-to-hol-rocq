(** Exact next phases of the source critical section, recovered from an
    actual lock-controlled advance rather than supplied callback permits. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerDeferredLock SourceDeferredCriticalStages SourceDeferredTreeValues.
Unset Implicit Arguments.
Module SourceDeferredCriticalAdvance.
Theorem tick who s out:SourceSchedulerDeferredLock.advance who s=Some out->
 SourceDeferredCriticalStages.tick(SourceSchedulerDeferredLock.queue s)=Some(SourceSchedulerDeferredLock.queue out).
Proof.
 unfold SourceSchedulerDeferredLock.advance;destruct(SourceSchedulerDeferredLock.active s)as[current|];[|discriminate];destruct(who=?current);[|discriminate].
 destruct(SourceDeferredCriticalStages.tick(SourceSchedulerDeferredLock.queue s))as[next|]eqn:Tick;[|discriminate];intro Run;injection Run as Out;subst out;reflexivity.
Qed.
Theorem inserted who s out records:SourceSchedulerDeferredLock.advance who s=Some out->
 SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue s)=SourceDeferredCriticalStages.EnqueueTree records->
 SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue out)=SourceDeferredCriticalStages.EnqueueCount(length records).
Proof.
 intros Run Phase;pose proof(tick who s out Run)as Tick;unfold SourceDeferredCriticalStages.tick in Tick;rewrite Phase in Tick;injection Tick as Next;rewrite<-Next;reflexivity.
Qed.
Theorem added who s out amount:SourceSchedulerDeferredLock.advance who s=Some out->
 SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue s)=SourceDeferredCriticalStages.EnqueueCount amount->
 SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue out)=SourceDeferredCriticalStages.Finished None.
Proof.
 intros Run Phase;pose proof(tick who s out Run)as Tick;unfold SourceDeferredCriticalStages.tick in Tick;rewrite Phase in Tick;injection Tick as Next;rewrite<-Next;reflexivity.
Qed.
Theorem removed who s out:SourceSchedulerDeferredLock.advance who s=Some out->
 SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue s)=SourceDeferredCriticalStages.PopTree->
 SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue out)=
 match fst(SourceDeferredTreeValues.pop(SourceDeferredCriticalStages.tree(SourceSchedulerDeferredLock.queue s)))with
 |None=>SourceDeferredCriticalStages.Finished None|Some key=>SourceDeferredCriticalStages.PopCount key end.
Proof.
 intros Run Phase;pose proof(tick who s out Run)as Tick;unfold SourceDeferredCriticalStages.tick in Tick;rewrite Phase in Tick.
 destruct(SourceDeferredTreeValues.pop(SourceDeferredCriticalStages.tree(SourceSchedulerDeferredLock.queue s)))as[answer tree];injection Tick as Next;rewrite<-Next;reflexivity.
Qed.
Theorem subtracted who s out key:SourceSchedulerDeferredLock.advance who s=Some out->
 SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue s)=SourceDeferredCriticalStages.PopCount key->
 SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue out)=SourceDeferredCriticalStages.Finished(Some key).
Proof.
 intros Run Phase;pose proof(tick who s out Run)as Tick;unfold SourceDeferredCriticalStages.tick in Tick;rewrite Phase in Tick;injection Tick as Next;rewrite<-Next;reflexivity.
Qed.
End SourceDeferredCriticalAdvance.
Print Assumptions SourceDeferredCriticalAdvance.removed.
