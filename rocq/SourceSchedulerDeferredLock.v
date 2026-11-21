(** Deferred tree/count stages run while their caller owns the scheduler
    mutex. Other callers can request it and notifications can arrive at
    any stage. Count reads expose the actual intermediate value. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerMutex SourceDeferredCriticalStages
 SourceDeferredTreeBatch SourceTreeCore SourceTreeSet.
Unset Implicit Arguments.
Module SourceSchedulerDeferredLock.
Record State:=mkState{mutex:SourceSchedulerMutex.State;queue:SourceDeferredCriticalStages.State;active:option nat}.
Definition initial:=mkState SourceSchedulerMutex.initial
 (SourceDeferredCriticalStages.mkState SourceTreeCore.Leaf 0(SourceDeferredCriticalStages.Finished None))None.
Definition Valid s:=SourceSchedulerMutex.Valid(mutex s) /\ SourceDeferredCriticalStages.Valid(queue s) /\
 match active s with
 |None=>exists answer,SourceDeferredCriticalStages.phase(queue s)=SourceDeferredCriticalStages.Finished answer
 |Some who=>SourceSchedulerMutex.owner(mutex s)=Some who end.
Definition enqueue who records s:=mkState(mutex s)
 (SourceDeferredCriticalStages.mkState(SourceDeferredCriticalStages.tree(queue s))(SourceDeferredCriticalStages.count(queue s))
 (SourceDeferredCriticalStages.EnqueueTree records))(Some who).
Definition pop who s:=mkState(mutex s)
 (SourceDeferredCriticalStages.mkState(SourceDeferredCriticalStages.tree(queue s))(SourceDeferredCriticalStages.count(queue s))
 SourceDeferredCriticalStages.PopTree)(Some who).
Definition advance who s:=match active s with
 |None=>None|Some current=>if who=?current then match SourceDeferredCriticalStages.tick(queue s)with
  |None=>None|Some next=>Some(mkState(mutex s)next(active s))end else None end.
Definition finish who s:=match active s,SourceDeferredCriticalStages.phase(queue s)with
 |Some current,SourceDeferredCriticalStages.Finished _=>if who=?current then
  match SourceSchedulerMutex.unlock who(mutex s)with None=>None|Some next=>Some(mkState next(queue s)None)end else None
 |_,_=>None end.
Definition sync s next:=mkState next(queue s)(active s).
Definition read_count s:=SourceDeferredCriticalStages.count(queue s).
Theorem initialized:Valid initial.
Proof.
 split;[apply SourceSchedulerMutex.initialized|split;[split;[apply SourceTreeSet.empty|reflexivity]|exists None;reflexivity]].
Qed.
Theorem inactive_agreement s:Valid s->active s=None->SourceDeferredCriticalStages.count(queue s)=SourceTreeCore.size(SourceDeferredCriticalStages.tree(queue s)).
Proof.
 intros[_[Queue Status]]Inactive;rewrite Inactive in Status;destruct Status as[answer Phase].
 eapply SourceDeferredCriticalStages.before_unlock;[exact Queue|exact Phase].
Qed.
Theorem enqueue_started who records s:Valid s->active s=None->SourceSchedulerMutex.owner(mutex s)=Some who->
 SourceDeferredTreeBatch.Fresh records(SourceDeferredCriticalStages.tree(queue s))->Valid(enqueue who records s).
Proof.
 intros Before Inactive Own Fresh;split;[exact(proj1 Before)|split;[split;[exact(proj1(proj1(proj2 Before)))|split]|exact Own]].
 - exact(inactive_agreement s Before Inactive).
 - exact Fresh.
Qed.
Theorem pop_started who s:Valid s->active s=None->SourceSchedulerMutex.owner(mutex s)=Some who->Valid(pop who s).
Proof.
 intros Before Inactive Own;split;[exact(proj1 Before)|split;[split;[exact(proj1(proj1(proj2 Before)))|]|exact Own]].
 exact(inactive_agreement s Before Inactive).
Qed.
Theorem advanced who s out:Valid s->advance who s=Some out->Valid out.
Proof.
 intros[Mutex[Queue Status]]Run;unfold advance in Run;destruct(active s)as[current|]eqn:Active;[|discriminate].
 destruct(who=?current);[|discriminate];destruct(SourceDeferredCriticalStages.tick(queue s))as[next|]eqn:Tick;[|discriminate].
 injection Run as Out;subst out;split;[exact Mutex|split;[eapply SourceDeferredCriticalStages.one;[exact Queue|exact Tick]|]].
 cbn[active mutex];exact Status.
Qed.
Theorem finished who s out:Valid s->finish who s=Some out->Valid out /\ active out=None /\
 read_count out=SourceTreeCore.size(SourceDeferredCriticalStages.tree(queue out)).
Proof.
 intros[Mutex[Queue Status]]Run;unfold finish in Run;destruct(active s)as[current|]eqn:Active;
 destruct(SourceDeferredCriticalStages.phase(queue s))as[records|amount| |key|answer]eqn:Phase;try discriminate.
 destruct(who=?current);[|discriminate];destruct(SourceSchedulerMutex.unlock who(mutex s))as[next|]eqn:Unlock;[|discriminate].
 injection Run as Out;subst out;split;[split;[eapply SourceSchedulerMutex.unlocked;[exact Mutex|exact Unlock]|split;[exact Queue|exists answer;exact Phase]]|split;[reflexivity|]].
 unfold read_count;cbn[queue];eapply SourceDeferredCriticalStages.before_unlock;[exact Queue|exact Phase].
Qed.
Theorem synced s next:Valid s->SourceSchedulerMutex.Step(mutex s)next->
 (forall who,active s=Some who->SourceSchedulerMutex.owner next=Some who)->Valid(sync s next).
Proof.
 intros[Mutex[Queue Status]]Run Owner;split;[eapply SourceSchedulerMutex.one;[exact Mutex|exact Run]|split;[exact Queue|]].
 cbn[sync active mutex queue];destruct(active s)as[who|]eqn:Active;[apply Owner;reflexivity|exact Status].
Qed.
Theorem writer_owns s who:Valid s->active s=Some who->SourceSchedulerMutex.threads(mutex s)who=SourceSchedulerMutex.Held.
Proof.
 intros[Mutex[Queue Status]]Active;rewrite Active in Status;apply(proj1(Mutex who));exact Status.
Qed.
Theorem other_cannot_write s who other:Valid s->active s=Some who->other<>who->advance other s=None.
Proof. intros Before Active Different;unfold advance;rewrite Active;apply Nat.eqb_neq in Different;rewrite Different;reflexivity. Qed.
Theorem observed_enqueue_gap s amount:Valid s->SourceDeferredCriticalStages.phase(queue s)=SourceDeferredCriticalStages.EnqueueCount amount->
 read_count s+amount=SourceTreeCore.size(SourceDeferredCriticalStages.tree(queue s)).
Proof. intros[_[Queue _]]Phase;eapply SourceDeferredCriticalStages.enqueue_gap;[exact Queue|exact Phase]. Qed.
Theorem observed_pop_gap s key:Valid s->SourceDeferredCriticalStages.phase(queue s)=SourceDeferredCriticalStages.PopCount key->
 read_count s=S(SourceTreeCore.size(SourceDeferredCriticalStages.tree(queue s))).
Proof. intros[_[Queue _]]Phase;eapply SourceDeferredCriticalStages.pop_gap;[exact Queue|exact Phase]. Qed.
End SourceSchedulerDeferredLock.
Print Assumptions SourceSchedulerDeferredLock.finished.
Print Assumptions SourceSchedulerDeferredLock.writer_owns.
