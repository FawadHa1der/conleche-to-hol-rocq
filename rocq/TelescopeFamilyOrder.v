(** Full-arity order of curried family values. Invalid index spines are
    covered by the actual graph/point lambda semantics, rather than a
    fitting-spine premise. Progressive domain agreement is the N2 input. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  Family SpineModel HoleMono HoleFrame TelescopeAgreement.
Import ListNotations.
Unset Implicit Arguments.
Module TelescopeFamilyOrder.
Section Order.
Context {V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem full:forall fields rho rho' g g',
  TelescopeAgreement.Equal C M H cval env phi rho rho' fields->
  (forall xs,HoleMonotonicity.SpineFit cval env phi rho fields xs->g xs<>P.pt C M)->
  (forall xs,HoleMonotonicity.SpineFit cval env phi rho fields xs->g' xs<>P.pt C M)->
  (forall xs,HoleMonotonicity.SpineFit cval env phi rho fields xs->Families.Subset C(g xs)(g' xs))->
  forall xs,length xs=length fields->
  Families.Subset C
    (SpineModel.apps(MemberHoleFrames.holeFam C M H cval env phi rho fields g)xs)
    (SpineModel.apps(MemberHoleFrames.holeFam C M H cval env phi rho' fields g')xs).
Proof.
  intros fields rho rho' g g' domains typed typed' order xs count.
  rewrite <-(TelescopeAgreement.hole_family C M H cval env phi fields rho rho' domains g').
  destruct(P.decide M(HoleMonotonicity.SpineFit cval env phi rho fields xs))as[fit|notfit].
  - rewrite !(MemberHoleFrames.holeFam_app C M H cval env phi fields rho xs _ fit).
    exact(order xs fit).
  - pose proof(MemberHoleFrames.holeFam_nofit C M H cval env phi fields rho xs g g' typed typed' count notfit)as equal.
    change(SpineModel.apps(MemberHoleFrames.holeFam C M H cval env phi rho fields g)xs=
      SpineModel.apps(MemberHoleFrames.holeFam C M H cval env phi rho fields g')xs)in equal.
    rewrite equal.
    apply Families.subset_refl.
Qed.
End Order.
End TelescopeFamilyOrder.
Print Assumptions TelescopeFamilyOrder.full.
