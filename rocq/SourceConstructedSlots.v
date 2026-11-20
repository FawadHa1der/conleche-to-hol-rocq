(** Construct the unique complete logical slot array by executing each
    actual worker on its earlier slots. The construction terminates by
    record count, and the proved read locality discharges every future
    slot dependency without a supplied worker-result or fixed-point oracle. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceDeferredBase SourceWorkerResult SourcePredictionLookup
 SourcePublishedCommit SourceWorkerSlotPrefix.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedSlots.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)(missing:BlockInstall.BlockInstallation.BlockError).
Variables(ds:list Declaration)(hash:Name->nat)(parts:nat).
Let B:=SourcePredictionLookup.actual ds hash parts.
Let vis:=SourcePublishedCommit.counters ds hash parts.
Definition worker slots k:=SourceWorkerResult.workerRes mode fuel pins missing ds hash B slots vis k.
Definition step slots:=slots++[SourceWorkerResult.slotOfRes(worker slots(length slots))].
Fixpoint build n:SourceDeferredBase.Slots:=match n with 0=>[]|S n=>step(build n)end.
Lemma size n:length(build n)=n.
Proof.
 induction n;[reflexivity|cbn[build];unfold step;rewrite length_app,IHn;cbn[length];lia].
Qed.
Lemma earlier slots:SourceWorkerSlotPrefix.EqualBefore(length slots)slots(step slots).
Proof.
 intros k Inside;unfold step;rewrite nth_error_app1 by exact Inside;reflexivity.
Qed.
Theorem published:0<parts->forall n,n<=length ds->forall k,k<n->
 nth_error(build n)k=Some(SourceWorkerResult.slotOfRes(worker(build n)k)).
Proof.
 intro Parts;induction n as[|n IH];intros Bound k Inside;[lia|].
 assert(NextInside:k<length ds)by lia.
 assert(Stable:worker(build n)k=worker(build(S n))k).
 {unfold worker;apply SourceWorkerSlotPrefix.worker;[exact Parts|exact NextInside|].
  intros j Before;apply earlier;rewrite size;lia. }
 cbn[build]in Stable;unfold step in Stable;rewrite size in Stable.
 destruct(Nat.eq_dec k n)as[->|Different].
 - cbn[build];unfold step;rewrite nth_error_app2 by(rewrite size;lia).
   rewrite size,Nat.sub_diag;cbn[nth_error].
   exact(f_equal(fun r=>Some(SourceWorkerResult.slotOfRes r))Stable).
 - assert(Prior:k<n)by lia.
   cbn[build];unfold step;rewrite nth_error_app1 by(rewrite size;exact Prior).
   rewrite(IH ltac:(lia)k Prior),size.
   exact(f_equal(fun r=>Some(SourceWorkerResult.slotOfRes r))Stable).
Qed.
Definition all:=build(length ds).
Theorem complete:0<parts->forall k,k<length ds->
 nth_error all k=Some(SourceWorkerResult.slotOfRes(worker all k)).
Proof. intro Parts;apply published;[exact Parts|lia]. Qed.
Theorem unique slots:0<parts->
 (forall k,k<length ds->nth_error slots k=Some(SourceWorkerResult.slotOfRes(worker slots k)))->
 SourceWorkerSlotPrefix.EqualBefore(length ds)slots all.
Proof.
 intros Parts Published k Inside.
 assert(Prefix:forall n,n<=length ds->SourceWorkerSlotPrefix.EqualBefore n slots all).
 {induction n as[|n IH];intros Bound j Before;[lia|].
  destruct(Nat.eq_dec j n)as[->|Different].
  - rewrite(Published n ltac:(lia)),(complete Parts n ltac:(lia)).
    exact(f_equal(fun r=>Some(SourceWorkerResult.slotOfRes r))
     (SourceWorkerSlotPrefix.worker mode fuel pins missing ds hash parts n slots all Parts ltac:(lia)(IH ltac:(lia)))).
  - apply(IH ltac:(lia)j);lia. }
 apply(Prefix(length ds)ltac:(lia)k Inside).
Qed.
End Program.
End SourceConstructedSlots.
Print Assumptions SourceConstructedSlots.complete.
Print Assumptions SourceConstructedSlots.unique.
