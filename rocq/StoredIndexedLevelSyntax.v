(** Concrete universe congruence for an indexed stored datum. Every
    expression telescope is the retained raw syntax; only its recorded
    sort and index universes require pointwise evaluation congruence. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  StoredIndexedDatum StoredLevelSyntax.
Unset Implicit Arguments.
Module StoredIndexedLevelSyntax.
Section Indexed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(env:Env)(cval:Name->(Name->nat)->V)(names:list Name)
  (level:(Name->nat)->nat)(indexLevel:nat->(Name->nat)->nat)
  (params:list Expr)(ownParams ids:nat->list Expr)
  (fields results:nat->list(list Expr))(ctorName:nat->nat->Name).
Hypothesis sort:forall phi psi,(forall n,phi n=psi n)->level phi=level psi.
Hypothesis indices:forall phi psi,(forall n,phi n=psi n)->forall c,indexLevel c phi=indexLevel c psi.
Hypothesis values:forall n phi psi,(forall k,phi k=psi k)->cval n phi=cval n psi.
Theorem holds:StoredLevelSyntax.Holds(StoredIndexedDatum.datum C M H env cval names level indexLevel params ownParams ids fields results ctorName).
Proof.
  intros phi psi equal;constructor;try reflexivity.
  - exact(sort phi psi equal).
  - exact(indices phi psi equal).
  - intro n;exact(values n phi psi equal).
Qed.
End Indexed.
End StoredIndexedLevelSyntax.
Print Assumptions StoredIndexedLevelSyntax.holds.
