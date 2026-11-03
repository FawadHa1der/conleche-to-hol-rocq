(** The graph recursor becomes the source's curried index/major function.
    At index level zero, hereditary propositional index domains justify
    tuple projection; arbitrary indices use the positive tuple regime. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Syntax Denotes Semantics SpineModel
  HoleMono HoleFrame TupleTower TupleProjection UnionRec RecursiveHypothesis.
Import ListNotations.
Unset Implicit Arguments.
Module CurriedIndexRecursor.
Section Curry.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(k:nat)(u:nat->nat)
  (ids:nat->list Expr)(params:nat->V)(carrier:nat->V)(motives:nat->V)(rec:V->V)(outLevel:nat).
Local Abbreviation indices:=(MemberHoleFrames.indices C M H cval env phi u ids params).
Definition value m:=MemberHoleFrames.holeFam C M H cval env phi params(ids m)
  (fun xs=>lamV(P.app C M(carrier m)(TupleTowers.tupW C M(u m)xs))
    (fun x=>rec(UnionRecursion.tagged C M m(TupleTowers.tupW C M(u m)xs)x))).
Definition type m:=RecursiveHypothesis.piArgs C M H cval env phi params(ids m)
  (fun xs=>piV(P.app C M(carrier m)(TupleTowers.tupW C M(u m)xs))
    (fun x=>SpineModel.apps(motives m)(xs++[x]))).
Hypothesis index_props:forall m,m<k->u m=0->TupleTowers.PropS C M(TupleTowers.teleOfFields C M H cval env phi params(ids m)).
Hypothesis motives_typed:forall m i x,m<k->i ∈ indices m->x ∈ P.app C M(carrier m)i->
  SpineModel.apps(motives m)(TupleTowers.projList C M(length(ids m))i++[x]) ∈ typeU outLevel.
Hypothesis rec_typed:forall m i x,m<k->i ∈ indices m->x ∈ P.app C M(carrier m)i->
  rec(UnionRecursion.tagged C M m i x) ∈ SpineModel.apps(motives m)(TupleTowers.projList C M(length(ids m))i++[x]).
Theorem index_projection:forall m xs,m<k->HoleMonotonicity.SpineFit cval env phi params(ids m)xs->
  TupleTowers.projList C M(length(ids m))(TupleTowers.tupW C M(u m)xs)=xs.
Proof.
  intros m xs hm hx;apply(TupleProjection.projList_tupW C M H(u m)(length(ids m))(TupleTowers.teleOfFields C M H cval env phi params(ids m))xs).
  - exact(index_props m hm).
  - apply(TupleTowers.fitsS_fields C M H cval env phi);exact hx.
Qed.
Theorem value_mem:forall m,m<k->value m ∈ type m.
Proof.
  intros m hm;unfold value,type;apply(RecursiveHypothesis.holeFam_mem_piArgs C M H cval env phi).
  - intros xs hxs;apply lamV_mem.
    + intros x hx;pose proof(rec_typed m(TupleTowers.tupW C M(u m)xs)x hm(MemberHoleFrames.indices_fit C M H cval env phi u ids params m xs hxs)hx)as hr.
      rewrite(index_projection m xs hm hxs)in hr;exact hr.
    + intros x hx;apply(@IsTy_of_mem_typeU V ST outLevel).
      pose proof(motives_typed m(TupleTowers.tupW C M(u m)xs)x hm(MemberHoleFrames.indices_fit C M H cval env phi u ids params m xs hxs)hx)as ht.
      rewrite(index_projection m xs hm hxs)in ht;exact ht.
  - intros xs hx;apply IsTy_piV.
Qed.
Theorem value_app:forall m xs x,HoleMonotonicity.SpineFit cval env phi params(ids m)xs->
  x ∈ P.app C M(carrier m)(TupleTowers.tupW C M(u m)xs)->
  SpineModel.apps(value m)(xs++[x])=rec(UnionRecursion.tagged C M m(TupleTowers.tupW C M(u m)xs)x).
Proof.
  intros m xs x hxs hx;rewrite SpineModel.apps_append;unfold value.
  rewrite(MemberHoleFrames.holeFam_app C M H cval env phi(ids m)params xs _ hxs);cbn[SpineModel.apps].
  exact(@app_lamV V ST(fun z=>rec(UnionRecursion.tagged C M m(TupleTowers.tupW C M(u m)xs)z))_ x hx).
Qed.
End Curry.
Section Prefix.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(base:nat->V)(prefix:list Expr).
Definition full(valueAt:list V->V):=MemberHoleFrames.holeFam C M H cval env phi base prefix valueAt.
Theorem full_mem:forall valueAt typeAt,
  (forall xs,HoleMonotonicity.SpineFit cval env phi base prefix xs->valueAt xs ∈ˢ typeAt xs)->
  (forall xs,HoleMonotonicity.SpineFit cval env phi base prefix xs->IsTy(typeAt xs))->
  full valueAt ∈ˢ RecursiveHypothesis.piArgs C M H cval env phi base prefix typeAt.
Proof. intros;apply RecursiveHypothesis.holeFam_mem_piArgs;assumption. Qed.
Theorem full_app:forall valueAt xs,HoleMonotonicity.SpineFit cval env phi base prefix xs->SpineModel.apps(full valueAt)xs=valueAt xs.
Proof. intros;apply(MemberHoleFrames.holeFam_app C M H cval env phi prefix base xs valueAt);assumption. Qed.
End Prefix.
End CurriedIndexRecursor.
Print Assumptions CurriedIndexRecursor.value_mem.
Print Assumptions CurriedIndexRecursor.value_app.
