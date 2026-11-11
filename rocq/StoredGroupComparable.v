(** Both candidate tuples in a reached group are independently typed.
    Swapping them, or reusing the left one, preserves that real typing
    condition and hence the accessibility comparison laws. *)
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  HoleMono StoredLfpDatum StoredGroupRelation NestedComparableRelation.
Unset Implicit Arguments.
Module StoredGroupComparable.
Section Relation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(datum:StoredLfpDatum.Data V)(grp:list(Name*Expr))(psi:Name->nat)
  (parameters:(nat->V)->nat->V)(r:@HoleMonotonicity.FrameRel V).
Theorem symmetric:NestedComparableRelation.Symmetric r->
  NestedComparableRelation.Symmetric(StoredGroupRelation.Rel C M H datum grp psi parameters r).
Proof.
  intro symmetric;apply NestedComparableRelation.extend_symmetric;[exact symmetric|].
  intros rho rho' xs ys[X[Y[typed[typed'[-> ->]]]]].
  exists Y,X;repeat split;assumption||reflexivity.
Qed.
Theorem left:NestedComparableRelation.LeftReflexive r->
  NestedComparableRelation.LeftReflexive(StoredGroupRelation.Rel C M H datum grp psi parameters r).
Proof.
  intro left;apply NestedComparableRelation.extend_left;[exact left|].
  intros rho rho' xs ys[X[Y[typed[typed'[-> ->]]]]].
  exists X,X;repeat split;assumption||reflexivity.
Qed.
End Relation.
End StoredGroupComparable.
Print Assumptions StoredGroupComparable.symmetric.
