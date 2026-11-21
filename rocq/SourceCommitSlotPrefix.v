(** A slot validation reads only the records belonging to its checked
    counter interval. Duplicate-name hits outside that interval fail the
    counter comparison before any slot value can affect the Boolean. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax SourceDeferredBase SourceDeferredSlots SourceWorkerSlotPrefix
 SourcePredictionLookup SourcePredictionPast SourceSkelCounters SourceInstallSkel.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCommitSlotPrefix.
Module D:=SourceDeferredSlots.
Module B:=SourceDeferredBase.
Module P:=SourceSkelCounters.
Lemma firstn_next A(xs:list A):forall k x,nth_error xs k=Some x->
 firstn(S k)xs=firstn k xs++[x].
Proof.
 induction xs as[|a xs IH];intros[|k]x At;try discriminate.
 - inversion At;reflexivity.
 - cbn[firstn nth_error]in *;rewrite(IH k x At);reflexivity.
Qed.
Lemma end_next ds k d:nth_error ds k=Some d->
 P.predictedEnd(firstn(S k)ds)0=P.predictedEnd(firstn k ds)0+length(SourceInstallSkel.predictSlots d).
Proof.
 intro At;rewrite(firstn_next _ ds k d At);unfold P.predictedEnd;rewrite fold_left_app;reflexivity.
Qed.
Theorem slot ds hash parts limit left right Q v ci:0<parts->
 SourceWorkerSlotPrefix.EqualBefore limit left right->v<P.predictedEnd(firstn limit ds)0->
 D.slotOk hash(SourcePredictionLookup.actual ds hash parts)left Q v ci=
 D.slotOk hash(SourcePredictionLookup.actual ds hash parts)right Q v ci.
Proof.
 intros Parts Equal Bound;unfold D.slotOk.
 destruct(B.baseGet hash(SourcePredictionLookup.actual ds hash parts)(ci_name ci))as[[c[r j]]|]eqn:Hit;[|reflexivity].
 destruct(c=?v)eqn:Counter;[|reflexivity];apply Nat.eqb_eq in Counter;subst c.
 pose proof(SourcePredictionPast.at_record ds hash parts limit(ci_name ci)v r j Parts Hit Bound)as Past.
 unfold D.slotIs,D.slotTablesIs,B.slotGet,B.slotTables;rewrite(Equal r Past);reflexivity.
Qed.
Theorem slots ds hash parts limit left right Q L:forall v,0<parts->
 SourceWorkerSlotPrefix.EqualBefore limit left right->v+length L<=P.predictedEnd(firstn limit ds)0->
 D.slotsOk hash(SourcePredictionLookup.actual ds hash parts)left Q v L=
 D.slotsOk hash(SourcePredictionLookup.actual ds hash parts)right Q v L.
Proof.
 induction L as[|ci L IH];intros v Parts Equal Bound;[reflexivity|].
 cbn[length]in Bound;cbn[D.slotsOk].
 rewrite(slot ds hash parts limit left right Q v ci Parts Equal ltac:(lia)),
 (IH(S v)Parts Equal ltac:(lia));reflexivity.
Qed.
Theorem commit ds hash parts limit left right v L Q:0<parts->
 SourceWorkerSlotPrefix.EqualBefore limit left right->v+length L<=P.predictedEnd(firstn limit ds)0->
 D.commitOk hash(SourcePredictionLookup.actual ds hash parts)left v L Q=
 D.commitOk hash(SourcePredictionLookup.actual ds hash parts)right v L Q.
Proof. intros Parts Equal Bound;unfold D.commitOk;rewrite(slots ds hash parts limit left right Q L v Parts Equal Bound);reflexivity. Qed.
End SourceCommitSlotPrefix.
Print Assumptions SourceCommitSlotPrefix.commit.
