(** Raw reference ticks preserve the transaction owner. In particular,
    the paired scheduler's ordinary-step partition imposes no additional
    runtime guard on an executable underlying tree or count tick. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceDeferredConcurrentRefs SourceDeferredConcurrentExecution
 SourceDeferredTreeRelease SourceDeferredCountRelease SourceSchedulerDeferredLock
 SourceDeferredCriticalStages SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourceDeferredRawFrames.
Definition Body s out:=SourceDeferredConcurrentExecution.Step s out /\ SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control out)=SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control s).
Lemma advanced who s out:SourceSchedulerDeferredLock.advance who s=Some out->SourceSchedulerDeferredLock.active out=SourceSchedulerDeferredLock.active s.
Proof.
 unfold SourceSchedulerDeferredLock.advance;destruct(SourceSchedulerDeferredLock.active s)as[current|]eqn:Active;[|discriminate];destruct(who=?current);[|discriminate].
 destruct(SourceDeferredCriticalStages.tick(SourceSchedulerDeferredLock.queue s));[|discriminate];intro Run;injection Run as Out;subst out;cbn[SourceSchedulerDeferredLock.active];reflexivity.
Qed.
Lemma tree_observed s raw event out:SourceDeferredConcurrentRefs.observe_tree s raw event=Some out->SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control out)=SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control s).
Proof.
 unfold SourceDeferredConcurrentRefs.observe_tree;destruct event as[|owner value|owner old answer next|owner old next];
 try(intro Run;injection Run as Out;subst out;reflexivity).
 destruct(SourceSchedulerDeferredLock.advance owner(SourceDeferredConcurrentRefs.control s))as[control|]eqn:Advance;[|discriminate].
 intro Run;injection Run as Out;subst out;eapply advanced;exact Advance.
Qed.
Lemma count_observed s raw event out:SourceDeferredConcurrentRefs.observe_count s raw event=Some out->SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control out)=SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control s).
Proof.
 unfold SourceDeferredConcurrentRefs.observe_count;destruct event as[|owner value|owner old answer next|owner old next];
 try(intro Run;injection Run as Out;subst out;reflexivity).
 destruct(SourceSchedulerDeferredLock.advance owner(SourceDeferredConcurrentRefs.control s))as[control|]eqn:Advance;[|discriminate].
 intro Run;injection Run as Out;subst out;eapply advanced;exact Advance.
Qed.
Theorem tree_ticked s who raw event:SourceDeferredConcurrentRefs.Valid s->SourceTypedRefProtocol.tick who(SourceDeferredConcurrentRefs.tree_ref s)=Some(raw,event)->exists out,
 Body s out /\ SourceDeferredConcurrentRefs.advance_tree who s=Some(out,event).
Proof.
 intros Before Tick;destruct(SourceDeferredTreeRelease.ticked s who raw event Before Tick)as[out[Observe[Valid Actual]]].
 exists out;split;[split;[eapply SourceDeferredConcurrentExecution.tree_tick;[exact Tick|exact Observe]|eapply tree_observed;exact Observe]|exact Actual].
Qed.
Theorem count_ticked s who raw event:SourceDeferredConcurrentRefs.Valid s->SourceTypedRefProtocol.tick who(SourceDeferredConcurrentRefs.count_ref s)=Some(raw,event)->exists out,
 Body s out /\ SourceDeferredConcurrentRefs.advance_count who s=Some(out,event).
Proof.
 intros Before Tick;destruct(SourceDeferredCountRelease.ticked s who raw event Before Tick)as[out[Observe[Valid Actual]]].
 exists out;split;[split;[eapply SourceDeferredConcurrentExecution.count_tick;[exact Tick|exact Observe]|eapply count_observed;exact Observe]|exact Actual].
Qed.
End SourceDeferredRawFrames.
Print Assumptions SourceDeferredRawFrames.tree_ticked.
Print Assumptions SourceDeferredRawFrames.count_ticked.
