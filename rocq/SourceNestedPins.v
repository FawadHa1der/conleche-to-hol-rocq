(** All executed auxiliary comparands are ready and read precisely their
    checked stored parameter vector in the selected prefix frame. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity BlockRecursor
  OpenTyping SourceModelExtension SourceNestedPinReady SourceComparisonValues IotaExecution HoleMono.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedPins.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping.
Section Pins.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(next:Env)(nextModel:EnvModel next).
Hypothesis extension:SourceModelExtension.Holds env(em_cval model)next(em_cval nextModel).
Theorem checked:forall theta ks us dep gamma rho base args pins,
  length gamma=dep->length us=length ks->
  Forall(fun e=>fvarRange e<=length args /\ bvarBound e=0 /\
    allLevelParamsDefined ks(readAt(length args)e)=true)pins->
  Forall(SourceComparisonValues.Ready next nextModel theta dep gamma rho)args->
  let phi:=Level_substFn theta ks us in
  let values:=map(fun a=>interp(em_cval nextModel)next theta rho(readAt dep a))args in
  let actual:=map(fun e=>IotaExecution.instSpine args(length args-1)
    (instantiateLevels ks us(abstractPrefix(length args)0 e)))pins in
  Forall(fun e=>WellDenoted(em_cval model)env phi(HoleMonotonicity.consList values base)(readAt(length args)e))pins->
  Forall(SourceComparisonValues.Ready next nextModel theta dep gamma rho)actual /\
  map(fun a=>interp(em_cval nextModel)next theta rho(readAt dep a))actual=
    map(fun e=>interp(em_cval model)env phi(HoleMonotonicity.consList values base)(readAt(length args)e))pins.
Proof.
  intros theta ks us dep gamma rho base args pins depth arity scoped ready phi values actual denoted.
  assert(each:forall e,In e pins->
    SourceComparisonValues.Ready next nextModel theta dep gamma rho
      (IotaExecution.instSpine args(length args-1)(instantiateLevels ks us(abstractPrefix(length args)0 e))) /\
    interp(em_cval nextModel)next theta rho(readAt dep
      (IotaExecution.instSpine args(length args-1)(instantiateLevels ks us(abstractPrefix(length args)0 e))))=
    interp(em_cval model)env phi(HoleMonotonicity.consList values base)(readAt(length args)e)).
  { intros e member;destruct(proj1(Forall_forall _ _)scoped e member)as[range[bound declared]].
    exact(SourceNestedPinReady.checked env model next nextModel extension theta ks us dep gamma rho base args e
      depth arity range bound declared ready(proj1(Forall_forall _ _)denoted e member)). }
  split.
  - unfold actual;apply Forall_map,Forall_forall;intros e member;exact(proj1(each e member)).
  - unfold actual;rewrite map_map;apply map_ext_in;intros e member;exact(proj2(each e member)).
Qed.
End Pins.
End SourceNestedPins.
Print Assumptions SourceNestedPins.checked.
