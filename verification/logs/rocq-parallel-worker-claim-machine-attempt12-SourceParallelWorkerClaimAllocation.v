(** Uncompiled source proof. Reachable allocation, not a premise on task
    handles, separates Main from worker actors and prevents a later spawn
    from overwriting an occupied worker slot. The origin is retained by
    every worker-PC update. Native task/thread/address correspondence is
    still separate; this proves the explicit abstract allocator only. *)
From Stdlib Require Import Lists.List.
From Stdlib Require Import Arith.PeanoNat.
From Stdlib Require Import micromega.Lia.
From ConLeche Require Import Syntax.
From ConLeche Require Import SourceDeferredBase.
From ConLeche Require Import SourceParallelWorkerClaimMachine.
From ConLeche Require Import SourceParallelInstallTaskOrigins.
From ConLeche Require Import SourceParallelInstallSpawnPrefix.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerClaimAllocation.
Definition Future(s:SourceParallelWorkerClaimMachine.State):=match SourceParallelWorkerClaimMachine.mainPC s with
 |SourceParallelInstallSpawnPrefix.Start=>forall observer,SourceParallelWorkerClaimMachine.workers s observer=None
 |SourceParallelInstallSpawnPrefix.Spawning _ next _=>forall lane,next<=lane->
   SourceParallelWorkerClaimMachine.workers s(S lane)=None
 |_=>True end.
Definition Recorded(s:SourceParallelWorkerClaimMachine.State):=forall actor value,
 SourceParallelWorkerClaimMachine.workers s actor=Some value->
 In(SourceParallelWorkerClaimMachine.origin value)(SourceParallelWorkerClaimMachine.origins s).
Lemma sequence_snoc amount:forall first,
 seq first(S amount)=seq first amount++[first+amount].
Proof.
 induction amount as[|amount IH];intro first.
 - cbn[seq app];rewrite Nat.add_0_r;reflexivity.
 - change(first::seq(S first)(S amount)=first::(seq(S first)amount++[first+S amount])).
   f_equal;rewrite IH;replace(S first+amount)with(first+S amount)by lia;reflexivity.
Qed.
Lemma updated_empty s actor old next runtime observer:
 SourceParallelWorkerClaimMachine.workers s actor=Some old->
 SourceParallelWorkerClaimMachine.workers s observer=None->
 SourceParallelWorkerClaimMachine.workers(SourceParallelWorkerClaimMachine.updated s actor next runtime)observer=None.
Proof.
 intros At Empty;change(SourceParallelWorkerClaimMachine.put(SourceParallelWorkerClaimMachine.workers s)actor next observer=None).
 destruct(Nat.eq_dec observer actor)as[Equal|Different].
 - subst observer;rewrite At in Empty;discriminate.
 - rewrite SourceParallelWorkerClaimMachine.put_other by exact Different;exact Empty.
Qed.
Lemma updated_future s actor old next runtime:
 SourceParallelWorkerClaimMachine.workers s actor=Some old->Future s->
 Future(SourceParallelWorkerClaimMachine.updated s actor next runtime).
Proof.
 intro At;unfold Future;cbn[SourceParallelWorkerClaimMachine.updated SourceParallelWorkerClaimMachine.mainPC].
 destruct(SourceParallelWorkerClaimMachine.mainPC s);intro Before;try exact I.
 - intro observer;eapply updated_empty;[exact At|apply Before].
 - intros lane Bound;eapply updated_empty;[exact At|apply Before;exact Bound].
Qed.
Lemma updated_recorded s actor birth old next runtime:
 SourceParallelWorkerClaimMachine.workers s actor=Some(SourceParallelWorkerClaimMachine.task birth old)->Recorded s->
 Recorded(SourceParallelWorkerClaimMachine.updated s actor(SourceParallelWorkerClaimMachine.task birth next)runtime).
Proof.
 intros At Before observer value Bound.
 change(SourceParallelWorkerClaimMachine.put(SourceParallelWorkerClaimMachine.workers s)actor
  (SourceParallelWorkerClaimMachine.task birth next)observer=Some value)in Bound.
 change(In(SourceParallelWorkerClaimMachine.origin value)(SourceParallelWorkerClaimMachine.origins s)).
 destruct(Nat.eq_dec observer actor)as[Equal|Different].
 - subst observer;rewrite SourceParallelWorkerClaimMachine.put_same in Bound;injection Bound as Equal;subst value.
   exact(Before actor(SourceParallelWorkerClaimMachine.task birth old)At).
 - rewrite SourceParallelWorkerClaimMachine.put_other in Bound by exact Different;exact(Before observer value Bound).
Qed.
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs sharedId:nat)(noMark:bool).
Definition Ordered(s:SourceParallelWorkerClaimMachine.State):=
 SourceParallelWorkerClaimMachine.origins s=SourceParallelInstallTaskOrigins.ordered sharedId noMark 0
  (SourceParallelInstallSpawnPrefix.taskList(SourceParallelWorkerClaimMachine.mainPC s)) /\
 match SourceParallelWorkerClaimMachine.mainPC s with
 |SourceParallelInstallSpawnPrefix.Spawning _ next handles=>handles=seq 0 next
 |_=>True end.
Lemma updated_ordered s actor next runtime:Ordered s->
 Ordered(SourceParallelWorkerClaimMachine.updated s actor next runtime).
Proof. exact(fun Before=>Before). Qed.
Theorem ordered_step s actor after:
 SourceParallelWorkerClaimMachine.Step ds hash base gate jobs sharedId noMark s actor after->Ordered s->Ordered after.
Proof.
 intro Run;destruct Run;intro Before;try exact Before;try(apply updated_ordered;exact Before).
 - unfold Ordered in Before;rewrite H in Before.
   destruct Before as[Ledger Trivial];split;[exact Ledger|reflexivity].
 - unfold Ordered in Before;rewrite H in Before.
   destruct Before as[Ledger Handles];cbn[SourceParallelInstallSpawnPrefix.taskList]in Ledger.
   unfold Ordered;cbn[SourceParallelWorkerClaimMachine.mainPC SourceParallelWorkerClaimMachine.origins SourceParallelInstallSpawnPrefix.taskList].
   split.
   + unfold SourceParallelInstallTaskOrigins.allocate;rewrite Ledger,SourceParallelInstallTaskOrigins.ordered_snoc.
     rewrite Handles,length_seq;reflexivity.
   + rewrite Handles,sequence_snoc;reflexivity.
 - unfold Ordered in Before;rewrite H in Before;destruct Before as[Ledger Handles].
   split;[exact Ledger|exact I].
Qed.
Theorem reachable_ordered stride programs actors after:
 SourceParallelWorkerClaimMachine.Runs ds hash base gate jobs sharedId noMark
 (SourceParallelWorkerClaimMachine.initial ds hash base gate jobs stride programs)actors after->Ordered after.
Proof.
 intro Run;assert(Initial:Ordered(SourceParallelWorkerClaimMachine.initial ds hash base gate jobs stride programs))
  by(split;[reflexivity|exact I]).
 revert Initial;induction Run as[s|s actor mid actors after First Rest IH];intro Before;[exact Before|].
 apply IH;eapply ordered_step;[exact First|exact Before].
Qed.
Definition Owned(s:SourceParallelWorkerClaimMachine.State):=forall actor value,
 SourceParallelWorkerClaimMachine.workers s actor=Some value->exists lane,
 actor=S lane /\ SourceParallelWorkerClaimMachine.origin value=
 SourceParallelInstallTaskOrigins.origin lane SourceParallelInstallTaskOrigins.Dedicated
  (SourceParallelInstallTaskOrigins.worker sharedId noMark lane).
Lemma updated_owned s actor birth old next runtime:
 SourceParallelWorkerClaimMachine.workers s actor=Some(SourceParallelWorkerClaimMachine.task birth old)->Owned s->
 Owned(SourceParallelWorkerClaimMachine.updated s actor(SourceParallelWorkerClaimMachine.task birth next)runtime).
Proof.
 intros At Before observer value Bound.
 change(SourceParallelWorkerClaimMachine.put(SourceParallelWorkerClaimMachine.workers s)actor
  (SourceParallelWorkerClaimMachine.task birth next)observer=Some value)in Bound.
 destruct(Nat.eq_dec observer actor)as[Equal|Different].
 - subst observer;rewrite SourceParallelWorkerClaimMachine.put_same in Bound;injection Bound as Equal;subst value.
   exact(Before actor(SourceParallelWorkerClaimMachine.task birth old)At).
 - rewrite SourceParallelWorkerClaimMachine.put_other in Bound by exact Different;exact(Before observer value Bound).
Qed.
Theorem future_step s actor after:
 SourceParallelWorkerClaimMachine.Step ds hash base gate jobs sharedId noMark s actor after->Future s->Future after.
Proof.
 intro Run;destruct Run;intro Before;try(eapply(updated_future s);eassumption).
 - unfold Future in Before;rewrite H in Before.
   cbn[Future SourceParallelWorkerClaimMachine.mainPC SourceParallelWorkerClaimMachine.workers];intros lane Bound;apply Before.
 - unfold Future in Before;rewrite H in Before.
   cbn[Future SourceParallelWorkerClaimMachine.mainPC SourceParallelWorkerClaimMachine.workers];intros other Bound.
   rewrite SourceParallelWorkerClaimMachine.put_other by lia;apply Before;lia.
 - exact I.
Qed.
Theorem recorded_step s actor after:
 SourceParallelWorkerClaimMachine.Step ds hash base gate jobs sharedId noMark s actor after->Recorded s->Recorded after.
Proof.
 intro Run;destruct Run;intro Before;try exact Before;try(eapply(updated_recorded s);eassumption).
 intros observer value Bound;cbn[SourceParallelWorkerClaimMachine.workers]in Bound.
 change(In(SourceParallelWorkerClaimMachine.origin value)
  (SourceParallelInstallTaskOrigins.allocate(SourceParallelWorkerClaimMachine.origins s)lane sharedId noMark lane)).
 unfold SourceParallelInstallTaskOrigins.allocate;apply in_or_app.
 destruct(Nat.eq_dec observer(S lane))as[Equal|Different].
 - subst observer;rewrite SourceParallelWorkerClaimMachine.put_same in Bound;injection Bound as Equal;subst value.
   right;left;reflexivity.
 - rewrite SourceParallelWorkerClaimMachine.put_other in Bound by exact Different;left;exact(Before observer value Bound).
Qed.
Theorem owned_step s actor after:
 SourceParallelWorkerClaimMachine.Step ds hash base gate jobs sharedId noMark s actor after->Owned s->Owned after.
Proof.
 intro Run;destruct Run;intro Before;try exact Before;try(eapply(updated_owned s);eassumption).
 intros observer value Bound;cbn[SourceParallelWorkerClaimMachine.workers]in Bound.
 destruct(Nat.eq_dec observer(S lane))as[Equal|Different].
 - subst observer;rewrite SourceParallelWorkerClaimMachine.put_same in Bound;injection Bound as Equal;subst value.
   exists lane;split;reflexivity.
 - rewrite SourceParallelWorkerClaimMachine.put_other in Bound by exact Different;exact(Before observer value Bound).
Qed.
Theorem reachable stride programs actors after:
 SourceParallelWorkerClaimMachine.Runs ds hash base gate jobs sharedId noMark
 (SourceParallelWorkerClaimMachine.initial ds hash base gate jobs stride programs)actors after->
 Future after /\ Recorded after /\ Owned after.
Proof.
 intro Run.
 assert(Initial:Future(SourceParallelWorkerClaimMachine.initial ds hash base gate jobs stride programs) /\
  Recorded(SourceParallelWorkerClaimMachine.initial ds hash base gate jobs stride programs) /\
  Owned(SourceParallelWorkerClaimMachine.initial ds hash base gate jobs stride programs)).
 { split;[intro;reflexivity|split;intros actor value Bound;discriminate]. }
 revert Initial;induction Run as[s|s actor mid actors after First Rest IH];intro Before;[exact Before|].
 destruct Before as[FutureBefore[RecordedBefore OwnedBefore]];apply IH;split.
 - eapply future_step;[exact First|exact FutureBefore].
 - split;[eapply recorded_step;[exact First|exact RecordedBefore]|eapply owned_step;[exact First|exact OwnedBefore]].
Qed.
(** Freshness is derived at the actual next spawn. It is not added to the
    machine constructor as a separate synchronization assumption. *)
Theorem next_spawn_fresh stride programs actors s time lane handles:
 SourceParallelWorkerClaimMachine.Runs ds hash base gate jobs sharedId noMark
 (SourceParallelWorkerClaimMachine.initial ds hash base gate jobs stride programs)actors s->
 SourceParallelWorkerClaimMachine.mainPC s=SourceParallelInstallSpawnPrefix.Spawning time lane handles->
 SourceParallelWorkerClaimMachine.workers s(S lane)=None.
Proof.
 intros History At;pose proof(proj1(reachable stride programs actors s History))as Available.
 unfold Future in Available;rewrite At in Available;apply Available;apply Nat.le_refl.
Qed.
Theorem next_spawn_preserves_occupied stride programs actors s time lane handles observer value:
 SourceParallelWorkerClaimMachine.Runs ds hash base gate jobs sharedId noMark
 (SourceParallelWorkerClaimMachine.initial ds hash base gate jobs stride programs)actors s->
 SourceParallelWorkerClaimMachine.mainPC s=SourceParallelInstallSpawnPrefix.Spawning time lane handles->
 SourceParallelWorkerClaimMachine.workers s observer=Some value->forall newborn,
 SourceParallelWorkerClaimMachine.put(SourceParallelWorkerClaimMachine.workers s)(S lane)newborn observer=Some value.
Proof.
 intros History At Occupied newborn;rewrite SourceParallelWorkerClaimMachine.put_other;[exact Occupied|].
 intro Equal;subst observer;rewrite(next_spawn_fresh stride programs actors s time lane handles History At)in Occupied;discriminate.
Qed.
Theorem reachable_origin stride programs actors s observer value:
 SourceParallelWorkerClaimMachine.Runs ds hash base gate jobs sharedId noMark
 (SourceParallelWorkerClaimMachine.initial ds hash base gate jobs stride programs)actors s->
 SourceParallelWorkerClaimMachine.workers s observer=Some value->exists lane,
 observer=S lane /\ SourceParallelWorkerClaimMachine.origin value=
 SourceParallelInstallTaskOrigins.origin lane SourceParallelInstallTaskOrigins.Dedicated
  (SourceParallelInstallTaskOrigins.worker sharedId noMark lane) /\
 In(SourceParallelWorkerClaimMachine.origin value)(SourceParallelWorkerClaimMachine.origins s).
Proof.
 intros History At;destruct(reachable stride programs actors s History)as[FutureNow[RecordedNow OwnedNow]].
 destruct(OwnedNow observer value At)as[lane[Actor Origin]].
 exists lane;split;[exact Actor|split;[exact Origin|exact(RecordedNow observer value At)]].
Qed.
End Program.
End SourceParallelWorkerClaimAllocation.
