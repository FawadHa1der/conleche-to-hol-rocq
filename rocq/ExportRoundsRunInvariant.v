(** The source RunsOK invariant: pairwise nonoverlapping index intervals and
    bounded rank intervals, with the exact append preservation law. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ExportRoundsRuns ExportRoundsFind.
Import ListNotations ExportRoundsRuns.
Unset Implicit Arguments.
Module ExportRoundsRunInvariant.
Fixpoint Separated rs:Prop:=match rs with
 |[]=>True|r::rs=>Forall(fun next=>ending r<=first next)rs/\Separated rs end.
Definition Range bound size r:=first r<=ending r/\ending r<=bound/\rankStart r+(ending r-first r)<=size.
Definition RunsOK rs bound size:=Separated rs/\Forall(Range bound size)rs.
Lemma nth_all A(P:A->Prop)xs default i:Forall P xs->i<length xs->P(nth i xs default).
Proof. intros All Bound;rewrite Forall_forall in All;apply All;apply nth_In;assumption. Qed.
Lemma separated_nth rs:forall i j,Separated rs->i<j->j<length rs->
 ending(nth i rs default)<=first(nth j rs default).
Proof.
 induction rs as[|r rs IH];intros[|i][|j]Separate Before Bound;cbn[length]in Bound;try lia.
 - destruct Separate as[All Tail];cbn[nth];eapply nth_all;[exact All|lia].
 - destruct Separate as[All Tail];cbn[nth];apply IH;auto;lia.
Qed.
Theorem ordered rs bound size:RunsOK rs bound size->ExportRoundsFind.Ordered rs.
Proof.
 intros[Separate All]i j Before Bound;destruct(Nat.eq_dec i j);[subst;lia|].
 pose proof(separated_nth rs i j Separate ltac:(lia)Bound)as Gap.
 pose proof(nth_all _ _ rs default i All ltac:(lia))as RangeI;unfold Range in RangeI;lia.
Qed.
Theorem mono rs bound size bound' size':RunsOK rs bound size->bound<=bound'->size<=size'->RunsOK rs bound' size'.
Proof.
 intros[Separate All]Bound Size;split;[exact Separate|].
 eapply Forall_impl;[|exact All];intros r RangeR;unfold Range in *;lia.
Qed.
Lemma separated_snoc rs z:Separated rs->(forall r,In r rs->ending r<=first z)->Separated(rs++[z]).
Proof.
 induction rs as[|r rs IH];intros Separate After;[split;[constructor|exact I]|].
 destruct Separate as[All Tail];split.
 - apply Forall_app;split;[exact All|constructor;[apply After;left;reflexivity|constructor]].
 - apply IH;[exact Tail|intros x Inside;apply After;right;exact Inside].
Qed.
Theorem snoc rs bound size z newBound newSize:RunsOK rs bound size->bound<=first z->first z<=ending z->
 ending z<=newBound->bound<=newBound->rankStart z+(ending z-first z)<=newSize->size<=newSize->
 RunsOK(rs++[z])newBound newSize.
Proof.
 intros[Separate All]Before ZRange ZBound Bound ZSize Size;split.
 - apply separated_snoc;[exact Separate|intros r Inside].
   rewrite Forall_forall in All;pose proof(All r Inside)as R;unfold Range in R;lia.
 - apply Forall_app;split.
   + eapply Forall_impl;[|exact All];intros r R;unfold Range in *;lia.
   + constructor;[unfold Range;auto|constructor].
Qed.
End ExportRoundsRunInvariant.
Print Assumptions ExportRoundsRunInvariant.ordered.
Print Assumptions ExportRoundsRunInvariant.snoc.
