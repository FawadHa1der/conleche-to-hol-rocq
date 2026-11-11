(** Collect finitely many constructor support bounds by ordinary set
    union. The proof chooses finitely many witnesses by list induction;
    it introduces no choice principle for functions on frames. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Family HoleAcc.
Import ListNotations.
Unset Implicit Arguments.
Module FiniteUniformBounds.
Section Bounds.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Context{I Frame:Type}.
Variables(w:nat)(equal:Frame->Frame->Prop).
Definition Invariant(bound:Frame->V):=forall rho rho',equal rho rho'->bound rho=bound rho'.
Definition Small(bound:Frame->V):=forall rho,HoleAccessibility.SmallAt C M w(bound rho).
Definition merge(A B:Frame->V)rho:=P.union C(P.pair C(A rho)(B rho)).
Lemma left:forall A B rho,Families.Subset C(A rho)(merge A B rho).
Proof. intros A B rho x member;apply(P.union_spec H);exists(A rho);split;[apply(P.pair_spec H);auto|exact member]. Qed.
Lemma right:forall A B rho,Families.Subset C(B rho)(merge A B rho).
Proof. intros A B rho x member;apply(P.union_spec H);exists(B rho);split;[apply(P.pair_spec H);auto|exact member]. Qed.
Lemma small_merge:forall A B,Small A->Small B->Small(merge A B).
Proof.
  intros A B first second rho positive;apply(P.tg_union_mem M H);[apply(P.tg_positive M H);exact positive|].
  apply(P.tg_pair_mem M H);[apply(P.tg_positive M H);exact positive|apply first;exact positive|apply second;exact positive].
Qed.
Lemma invariant_merge:forall A B,Invariant A->Invariant B->Invariant(merge A B).
Proof. intros A B first second rho rho' relation;unfold merge;rewrite(first rho rho' relation),(second rho rho' relation);reflexivity. Qed.
Variable Holds:I->(Frame->V)->Prop.
Hypothesis enlarge:forall i A B,(forall rho,Families.Subset C(A rho)(B rho))->Holds i A->Holds i B.
Theorem collect:forall entries,
  (forall i,In i entries->exists bound,Small bound/\Invariant bound/\Holds i bound)->
  exists bound,Small bound/\Invariant bound/\forall i,In i entries->Holds i bound.
Proof.
  induction entries as[|i entries ih];intro ready.
  - exists(fun _=>P.empty C M);split;[intros rho positive;apply(Families.empty_mem_tg C M H)|].
    split;[intros rho rho' relation;reflexivity|intros i impossible;contradiction].
  - destruct(ready i(or_introl eq_refl))as[A[smallA[invariantA first]]].
    destruct(ih(fun j member=>ready j(or_intror member)))as[B[smallB[invariantB rest]]].
    exists(merge A B);split;[apply small_merge;assumption|split;[apply invariant_merge;assumption|]].
    intros j[<-|member].
    + apply(enlarge i A(merge A B));[apply left|exact first].
    + apply(enlarge j B(merge A B));[apply right|exact(rest j member)].
Qed.
End Bounds.
End FiniteUniformBounds.
Print Assumptions FiniteUniformBounds.collect.
