(** Exact fineRes.set! accumulation from task receipts. Every receipt
    carries its claimed chunk's result; once all chunk indices occur,
    collection restores chunk order regardless of worker completion order. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsSet SourcePredictBuckets SourceDependencyChunkIndex.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDependencyFineResults.
Section Results.
Context(A:Type)(result:nat->A).
Definition put(acc:list(option A))(receipt:nat*A):=
 ExportRoundsSet.set(option A)acc(fst receipt)(Some(snd receipt)).
Definition collect receipts acc:=fold_left put receipts acc.
Definition run size receipts:=collect receipts(repeat None size).
Definition Valid receipts:=Forall(fun receipt=>snd receipt=result(fst receipt))receipts.
Lemma size receipts:forall acc,length(collect receipts acc)=length acc.
Proof.
 induction receipts;intro acc;[reflexivity|].
 change(length(collect receipts(put acc a))=length acc);rewrite IHreceipts;apply ExportRoundsSet.size.
Qed.
Lemma read receipts:Valid receipts->forall acc key,key<length acc->
 nth_error(collect receipts acc)key=
 if in_dec Nat.eq_dec key(map fst receipts)then Some(Some(result key))else nth_error acc key.
Proof.
 intro All;induction All as[|[index value]rest Value Rest IH];intros acc key Inside.
 - reflexivity.
 - change(nth_error(collect rest(put acc(index,value)))key=
    if in_dec Nat.eq_dec key(index::map fst rest)then Some(Some(result key))else nth_error acc key).
   rewrite(IH (put acc(index,value)) key ltac:(unfold put;rewrite ExportRoundsSet.size;exact Inside)).
   destruct(in_dec Nat.eq_dec key(map fst rest))as[InRest|Absent].
   + destruct(in_dec Nat.eq_dec key(index::map fst rest));[reflexivity|exfalso;apply n;right;exact InRest].
   + unfold put;cbn[fst snd];rewrite ExportRoundsSet.lookup.
     destruct(key=?index)eqn:Equal.
     * apply Nat.eqb_eq in Equal;subst index;assert(Bound:(key<?length acc)=true)by(apply Nat.ltb_lt;exact Inside).
       rewrite Bound;cbn[fst snd]in Value;rewrite Value.
       destruct(in_dec Nat.eq_dec key(key::map fst rest));[reflexivity|exfalso;apply n;left;reflexivity].
     * apply Nat.eqb_neq in Equal;destruct(in_dec Nat.eq_dec key(index::map fst rest));[exfalso;cbn[In]in i;intuition congruence|reflexivity].
Qed.
Theorem complete count receipts:Valid receipts->
 (forall key,key<count->In key(map fst receipts))->run count receipts=map Some(map result(seq 0 count)).
Proof.
 intros All Covered;apply nth_error_ext;intro key;unfold run.
 destruct(Nat.lt_ge_cases key count)as[Inside|Outside].
 - rewrite(read receipts All _ key ltac:(rewrite repeat_length;exact Inside)).
   destruct(in_dec Nat.eq_dec key(map fst receipts));[|exfalso;apply n;apply Covered;exact Inside].
   rewrite !nth_error_map,(SourceDependencyChunkIndex.sequence_at count 0 key Inside);reflexivity.
 - assert(Left:nth_error(collect receipts(repeat None count))key=None).
   {apply nth_error_None;rewrite size,repeat_length;exact Outside. }
   rewrite Left;symmetry;apply nth_error_None;rewrite !length_map,length_seq;exact Outside.
Qed.
End Results.
End SourceDependencyFineResults.
Print Assumptions SourceDependencyFineResults.complete.
