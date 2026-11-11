(** A well-typed telescope value is determined by its values on all
    fitting spines. The proof uses the derived lamV eta law at each Pi,
    including proof-valued and empty domains. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts SpineModel HoleMono HoleFrame.
Import ListNotations.
Unset Implicit Arguments.
Module HoleTelescopeEta.
Section Telescope.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem value:forall fields tail rho f g,
  WellDenoted cval env phi rho(InductiveBlocks.mkPis fields tail)->
  P.mem C f(interp cval env phi rho(InductiveBlocks.mkPis fields tail))->
  (forall xs,HoleMonotonicity.SpineFit cval env phi rho fields xs->SpineModel.apps f xs=g xs)->
  f=MemberHoleFrames.holeFam C M H cval env phi rho fields g.
Proof.
  induction fields as[|a fields IH];intros tail rho f g typed member same.
  - exact(same[]I).
  - cbn[InductiveBlocks.mkPis WellDenoted]in typed;destruct typed as[aw[atype[tailw tailt]]].
    cbn[InductiveBlocks.mkPis interp]in member;cbn[MemberHoleFrames.holeFam].
    rewrite <-(@lamV_eta V ST _ f _(member)tailt);apply lamV_congr;intros x inside.
    apply(IH tail(push x rho)(P.app C M f x)(fun xs=>g(x::xs))(tailw x inside)).
    + exact(@app_mem_piV V ST _ f x _ member inside).
    + intros xs fit;exact(same(x::xs)(conj inside fit)).
Qed.
Theorem prefix:forall fields tail rho xs f,
  WellDenoted cval env phi rho(InductiveBlocks.mkPis fields tail)->
  P.mem C f(interp cval env phi rho(InductiveBlocks.mkPis fields tail))->
  HoleMonotonicity.SpineFit cval env phi rho fields xs->
  WellDenoted cval env phi(HoleMonotonicity.consList xs rho)tail /\
  P.mem C(SpineModel.apps f xs)(interp cval env phi(HoleMonotonicity.consList xs rho)tail).
Proof.
  induction fields as[|a fields IH];intros tail rho[|x xs]f typed member fitted;
    cbn[HoleMonotonicity.SpineFit]in fitted;try contradiction;[exact(conj typed member)|].
  destruct fitted as[inside rest];cbn[InductiveBlocks.mkPis WellDenoted]in typed;destruct typed as[aw[atype[tailw tailt]]].
  exact(IH tail(push x rho)xs(P.app C M f x)(tailw x inside)(@app_mem_piV V ST _ f x _ member inside)rest).
Qed.
End Telescope.
End HoleTelescopeEta.
Print Assumptions HoleTelescopeEta.value.
