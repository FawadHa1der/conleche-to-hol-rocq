(** Accessibility compares two admissible frames symmetrically and can
    compare each admitted source with itself. These are the explicit
    structural relation laws in the upstream HoleRelA contract. They do
    not assert an order between candidate tuples. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  HoleMono HoleAcc NestedAccessibilityRelation.
Unset Implicit Arguments.
Module NestedComparableRelation.
Section Relation.
Context {V:Type}.
Definition Symmetric (r:@HoleMonotonicity.FrameRel V):Prop:=
  forall rho rho',r rho rho'->r rho' rho.
Definition LeftReflexive (r:@HoleMonotonicity.FrameRel V):Prop:=
  forall rho rho',r rho rho'->r rho rho.
Theorem extend_symmetric:forall r allowed,Symmetric r->
  (forall rho rho' xs ys,allowed rho rho' xs ys->allowed rho' rho ys xs)->
  Symmetric(NestedAccessibilityRelation.extend r allowed).
Proof.
  intros r allowed symmetric flip s s'[rho[rho'[xs[ys[related[admitted[-> ->]]]]]]].
  exists rho',rho,ys,xs;repeat split;try reflexivity.
  - exact(symmetric rho rho' related).
  - exact(flip rho rho' xs ys admitted).
Qed.
Theorem extend_left:forall r allowed,LeftReflexive r->
  (forall rho rho' xs ys,allowed rho rho' xs ys->allowed rho rho xs xs)->
  LeftReflexive(NestedAccessibilityRelation.extend r allowed).
Proof.
  intros r allowed left source s s'[rho[rho'[xs[ys[related[admitted[-> ->]]]]]]].
  exists rho,rho,xs,xs;repeat split;try reflexivity.
  - exact(left rho rho' related).
  - exact(source rho rho' xs ys admitted).
Qed.
End Relation.
Section Binders.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem under_symmetric:forall r a,Symmetric r->
  Symmetric(HoleAccessibility.underBoth C M H cval env phi r a).
Proof.
  intros r a symmetric s s'[x[rho[rho'[-> [-> [related[member member']]]]]]].
  exists x,rho',rho;repeat split;try reflexivity;try assumption.
  exact(symmetric rho rho' related).
Qed.
Theorem under_left:forall r a,LeftReflexive r->
  LeftReflexive(HoleAccessibility.underBoth C M H cval env phi r a).
Proof.
  intros r a left s s'[x[rho[rho'[-> [-> [related[member member']]]]]]].
  exists x,rho,rho;repeat split;try reflexivity;try assumption.
  exact(left rho rho' related).
Qed.
End Binders.
End NestedComparableRelation.
Print Assumptions NestedComparableRelation.under_left.
