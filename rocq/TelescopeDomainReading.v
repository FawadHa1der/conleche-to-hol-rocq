(** Pointwise domain readings between different source environments and
    valuations. This is stronger than equivalence of complete fitted
    spines and never derives domains from equality of Pi values. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  HoleMono TupleTower NormalTeleAcc.
Import ListNotations.
Unset Implicit Arguments.
Module TelescopeDomainReading.
Section Equality.
Context{V:Type}{ST:SetTheory V}.
Definition Reading:=(nat->V)->Expr->V.
Fixpoint Equal(left right:Reading)(rho rho':nat->V)(fs gs:list Expr):Prop:=match fs,gs with
  |[],[]=>True
  |f::fs,g::gs=>left rho f=right rho' g/\forall x,x ∈ˢ left rho f->Equal left right(push x rho)(push x rho')fs gs
  |_,_=>False end.
Theorem refl:forall read fs rho,Equal read read rho rho fs fs.
Proof. intros read fs;induction fs;intros rho;[exact I|split;[reflexivity|intros;apply IHfs]]. Qed.
Theorem symmetric:forall fs gs left right rho rho',Equal left right rho rho' fs gs->Equal right left rho' rho gs fs.
Proof.
  induction fs;intros[|g gs]left right rho rho' equal;cbn[Equal]in *;try contradiction;try exact I.
  destruct equal as[head tail];split;[symmetry;exact head|intros x member;apply IHfs;apply tail;rewrite head;exact member].
Qed.
Theorem transitive:forall fs gs hs left middle right rho rho' rho'',
  Equal left middle rho rho' fs gs->Equal middle right rho' rho'' gs hs->Equal left right rho rho'' fs hs.
Proof.
  induction fs;intros[|g gs][|h hs]left middle right rho rho' rho'' first second;cbn[Equal]in *;
    try contradiction;try exact I.
  destruct first as[head tail],second as[head' tail'];split;[etransitivity;[exact head|exact head']|].
  intros x member;eapply IHfs;[apply tail;exact member|apply tail';rewrite <-head;exact member].
Qed.
Theorem fits:forall fs gs cval env phi rho cval' env' phi' rho',
  Equal(interp cval env phi)(interp cval' env' phi')rho rho' fs gs->forall xs,
  HoleMonotonicity.SpineFit cval env phi rho fs xs<->HoleMonotonicity.SpineFit cval' env' phi' rho' gs xs.
Proof.
  induction fs;intros[|g gs]cval env phi rho cval' env' phi' rho' equal[|x xs];cbn[Equal HoleMonotonicity.SpineFit]in *;
    try contradiction;try tauto.
  destruct equal as[head tail];split;intros[member rest];split.
  - rewrite <-head;exact member.
  - apply(proj1(IHfs gs cval env phi(push x rho)cval' env' phi'(push x rho')(tail x member)xs));exact rest.
  - rewrite head;exact member.
  - apply(proj2(IHfs gs cval env phi(push x rho)cval' env' phi'(push x rho')
      (tail x ltac:(rewrite head;exact member))xs));exact rest.
Qed.
End Equality.
Section PrimitiveBounds.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Theorem bound:forall fs gs cval env phi rho cval' env' phi' rho',
  Equal(interp cval env phi)(interp cval' env' phi')rho rho' fs gs->forall w,
  TupleTowers.BoundS C M w(TupleTowers.teleOfFields C M H cval' env' phi' rho' gs)->
  TupleTowers.BoundS C M w(TupleTowers.teleOfFields C M H cval env phi rho fs).
Proof.
  induction fs;intros[|g gs]cval env phi rho cval' env' phi' rho' equal w bounded;cbn[Equal]in equal;
    try contradiction;[exact I|].
  destruct equal as[head tail];cbn[TupleTowers.teleOfFields TupleTowers.BoundS]in bounded|-*;split.
  - exact(eq_ind _(fun v=>P.mem C v(P.tg C M w))(proj1 bounded)_ (eq_sym head)).
  - intros x member;apply(IHfs gs cval env phi(push x rho)cval' env' phi'(push x rho')(tail x member)w).
    apply(proj2 bounded);exact(eq_ind _(P.mem C x)member _ head).
Qed.
Theorem fields_equal:forall fs gs cval env phi r,
  NormalTelescopeAccessibility.FieldsEqOn C M H cval env phi r fs gs->forall rho,r rho rho->
  Equal(interp cval env phi)(interp cval env phi)rho rho fs gs.
Proof.
  induction fs;intros[|g gs]cval env phi r equal rho related;cbn[NormalTelescopeAccessibility.FieldsEqOn Equal]in *;
    try contradiction;try exact I.
  destruct equal as[head tail];split;[exact(proj1(head rho rho related))|].
  intros x member;apply(IHfs gs cval env phi _ tail);exists x,rho,rho;repeat split;assumption||reflexivity.
Qed.
End PrimitiveBounds.
End TelescopeDomainReading.
Print Assumptions TelescopeDomainReading.bound.
