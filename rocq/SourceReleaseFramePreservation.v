(** Publication starts an actual fresh release frame; indexed call
    issuance preserves its data row and the activation ledger. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceReleaseFrameLifecycle SourceSchedulerReleaseTraversal ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceReleaseFramePreservation.
Lemma related_set(X Y:Type)(rel:X->Y->Prop)rows slots:Forall2 rel rows slots->
 forall key row next,nth_error rows key=Some row->rel row next->Forall2 rel rows(ExportRoundsSet.set Y slots key next).
Proof.
 intro Related;induction Related as[|row slot rows slots Pair Related IH];intros[|key]r next At New;try discriminate.
 - cbn[nth_error]in At;injection At as Equal;subst r;cbn[ExportRoundsSet.set];constructor;assumption.
 - cbn[ExportRoundsSet.set];constructor;[exact Pair|eapply IH;eassumption].
Qed.
Lemma read_same slots key old next:nth_error slots key=Some old->
 nth_error(ExportRoundsSet.set SourceReleaseFrameLifecycle.Slot slots key next)key=Some next.
Proof.
 intro At;rewrite ExportRoundsSet.lookup,Nat.eqb_refl.
 assert(Inside:(key<?length slots)=true)by(apply Nat.ltb_lt,nth_error_Some;rewrite At;discriminate).
 rewrite Inside;reflexivity.
Qed.
Lemma read_other slots key next index:index<>key->
 nth_error(ExportRoundsSet.set SourceReleaseFrameLifecycle.Slot slots key next)index=nth_error slots index.
Proof. intro Different;rewrite ExportRoundsSet.lookup;apply Nat.eqb_neq in Different;rewrite Different;reflexivity. Qed.
Theorem activated rows started slots key out:SourceReleaseFrameLifecycle.Valid rows started slots->SourceReleaseFrameLifecycle.activate rows key slots=Some out->
 SourceReleaseFrameLifecycle.Valid rows(key::started)out.
Proof.
 intros[Rows Active]Run;unfold SourceReleaseFrameLifecycle.activate in Run.
 destruct(nth_error rows key)as[row|]eqn:Row;destruct(nth_error slots key)as[slot|]eqn:At;try discriminate.
 injection Run as Out;subst out;split.
 - eapply related_set;[exact Rows|exact Row|split;[reflexivity|discriminate]].
 - intros index next Read;destruct(Nat.eq_dec index key)as[->|Different].
   + rewrite(read_same slots key slot _ At)in Read;injection Read as Equal;subst next;cbn[SourceReleaseFrameLifecycle.active In];intuition.
   + rewrite read_other in Read by exact Different;rewrite(Active index next Read);cbn[In];intuition congruence.
Qed.
Lemma right_lookup(X Y:Type)(rel:X->Y->Prop)rows slots:Forall2 rel rows slots->
 forall key slot,nth_error slots key=Some slot->exists row,nth_error rows key=Some row /\ rel row slot.
Proof.
 intro Related;induction Related as[|row old rows slots Pair Related IH];intros[|key]slot At;try discriminate.
 - cbn[nth_error]in At;injection At as Equal;subst slot;exists row;split;[reflexivity|exact Pair].
 - apply IH;exact At.
Qed.
Theorem issued rows started slots parent out key:SourceReleaseFrameLifecycle.Valid rows started slots->SourceReleaseFrameLifecycle.issue parent slots=Some(out,key)->
 SourceReleaseFrameLifecycle.Valid rows started out.
Proof.
 intros[Rows Active]Run;unfold SourceReleaseFrameLifecycle.issue in Run.
 destruct(nth_error slots parent)as[slot|]eqn:At;[|discriminate].
 destruct(SourceReleaseFrameLifecycle.active slot)eqn:Running;[|discriminate].
 destruct(nth_error(SourceSchedulerReleaseTraversal.dependencies(SourceReleaseFrameLifecycle.frame slot))(SourceSchedulerReleaseTraversal.position(SourceReleaseFrameLifecycle.frame slot)))as[value|]eqn:Read;[|discriminate].
 injection Run as Out Key;subst out value.
 destruct(right_lookup _ _ _ _ _ Rows parent slot At)as[row[Row[Data Dormant]]].
 split.
 - eapply related_set;[exact Rows|exact Row|split;[exact Data|discriminate]].
 - intros index next There;destruct(Nat.eq_dec index parent)as[->|Different].
   + rewrite(read_same slots parent slot _ At)in There;injection There as Equal;subst next;cbn[SourceReleaseFrameLifecycle.active].
     split;[intro;apply(proj1(Active parent slot At));exact Running|intro;reflexivity].
   + rewrite read_other in There by exact Different;apply Active;exact There.
Qed.
End SourceReleaseFramePreservation.
Print Assumptions SourceReleaseFramePreservation.activated.
Print Assumptions SourceReleaseFramePreservation.issued.
