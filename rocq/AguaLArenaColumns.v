(** The generic derived-column relations from LpColRel and DerRelBase.
    The same definitions support range, hash and level-parameter projections. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaTable.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaTable.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaColumns.
Definition derivedAt A I D (fallback:D) (tb:table A I D) i := nth i (derived tb) fallback.
Definition DerivedRelation A I D fallback (tb:table A I D) (P:nat->A->D->Prop) :=
  List.length (derived tb)=List.length (nodes tb) /\
  forall i x,nth_error (nodes tb) i=Some x -> P i x (derivedAt A I D fallback tb i).
Definition ColumnRelation A I D fallback arr (f:D->word) m t (tb:table A I D) :=
  DerivedRelation A I D fallback tb (fun i _ d=>readWord m (tierA arr t) (W (Z.of_nat i))=f d).
Definition ConstantColumn A I D fallback (P:D->Prop) (tb:table A I D) :=
  DerivedRelation A I D fallback tb (fun _ _ d=>P d).
Theorem derived_empty A I D fallback P : DerivedRelation A I D fallback (empty A I D) P.
Proof. split; [reflexivity|intros i x; cbn [empty nodes]; rewrite nth_error_nil; discriminate]. Qed.
Theorem column_empty A I D fallback arr f m t : ColumnRelation A I D fallback arr f m t (empty A I D).
Proof. apply derived_empty. Qed.
Theorem constant_empty A I D fallback P : ConstantColumn A I D fallback P (empty A I D).
Proof. apply derived_empty. Qed.
Theorem derived_outside A I D fallback tb P i : DerivedRelation A I D fallback tb P ->
  (List.length (nodes tb)<=i)%nat -> derivedAt A I D fallback tb i=fallback.
Proof. intros [Length Rel] Outside; unfold derivedAt; apply nth_overflow; lia. Qed.
Print Assumptions derived_empty.
End AguaLArenaColumns.
