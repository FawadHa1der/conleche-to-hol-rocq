(** A fitting prefix of a typed dependent function yields its actual
    partial-application value in the residual telescope. This includes
    proof-valued functions and requires no non-point argument. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts HoleMono SpineModel.
Import ListNotations.
Unset Implicit Arguments.
Module FittedApplication.
Section Application.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem fit:forall fields xs rho tail,HoleMonotonicity.SpineFit cval env phi rho fields xs->
  SpineModel.TeleFit cval env phi rho(InductiveBlocks.mkPis fields tail)xs
    (interp cval env phi(HoleMonotonicity.consList xs rho)tail).
Proof.
  induction fields as[|a fields ih];intros[|x xs]rho tail fitted;cbn[HoleMonotonicity.SpineFit]in fitted;try contradiction.
  - constructor.
  - cbn[InductiveBlocks.mkPis HoleMonotonicity.consList];constructor;[exact(proj1 fitted)|apply ih;exact(proj2 fitted)].
Qed.
Theorem member:forall fields xs rho tail f,HoleMonotonicity.SpineFit cval env phi rho fields xs->
  WellDenoted cval env phi rho(InductiveBlocks.mkPis fields tail)->
  f ∈ˢ interp cval env phi rho(InductiveBlocks.mkPis fields tail)->
  SpineModel.apps f xs ∈ˢ interp cval env phi(HoleMonotonicity.consList xs rho)tail.
Proof.
  intros fields xs rho tail f fitted typed value.
  exact(proj2(@SpineModel.slots_of_fit V ST cval env phi xs rho _ _ f(fit fields xs rho tail fitted)typed value)).
Qed.
End Application.
End FittedApplication.
Print Assumptions FittedApplication.member.
