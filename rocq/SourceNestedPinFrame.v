(** Executed auxiliary pins read the exact earlier checked argument in
    its selected prefix frame, across any actual environment extension. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity BlockRecursor
  OpenTyping SourceModelExtension SourceNestedPinDeclared IotaExecution HoleMono CtorReturn
  SourceFrame BoundedTelescopeFrames.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedPinFrame.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping.
Section Frame.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(next:Env)(nextModel:EnvModel next).
Hypothesis extension:SourceModelExtension.Holds env(em_cval model)next(em_cval nextModel).
Theorem checked:forall theta ks us dep rho base args e,
  length us=length ks->fvarRange e<=length args->bvarBound e=0->allLevelParamsDefined ks(readAt(length args)e)=true->
  Forall(fun a=>bvarBound a=0)args->
  Forall(fun a=>WellDenoted(em_cval nextModel)next theta rho(readAt dep a))args->
  let phi:=Level_substFn theta ks us in
  let values:=map(fun a=>interp(em_cval nextModel)next theta rho(readAt dep a))args in
  let pin:=IotaExecution.instSpine args(length args-1)(instantiateLevels ks us(abstractPrefix(length args)0 e))in
  WellDenoted(em_cval model)env phi(HoleMonotonicity.consList values base)(readAt(length args)e)->
  WellDenoted(em_cval nextModel)next theta rho(readAt dep pin) /\
  interp(em_cval nextModel)next theta rho(readAt dep pin)=
    interp(em_cval model)env phi(HoleMonotonicity.consList values base)(readAt(length args)e).
Proof.
  intros theta ks us dep rho base args e arity range bound declared framed ready phi values pin old.
  destruct(SourceModelExtension.denotation env(em_cval model)next(em_cval nextModel)extension
    _ phi _ old)as[same current].
  assert(closed:looseBVarsBounded(length args)(readAt(length args)e)=true).
  { apply SourceFrame.bounded_spec;unfold readAt;
      exact(BoundedTelescopeFrames.close_bound e(length args)0 ltac:(lia)range). }
  assert(agree:forall i,i<length args->
    HoleMonotonicity.consList values rho i=HoleMonotonicity.consList values base i).
  { intros i lower;apply ConstructorReturnReading.consList_low;unfold values;rewrite length_map;exact lower. }
  split.
  - unfold pin;apply(proj2(SourceNestedPinDeclared.denotation next nextModel theta ks us dep rho args e
      arity range declared framed ready)).
    apply(proj2(WellDenoted_bounded_ext(em_cval nextModel)next phi(readAt(length args)e)(length args)
      (HoleMonotonicity.consList values rho)(HoleMonotonicity.consList values base)closed agree));exact current.
  - unfold pin;rewrite(SourceNestedPinDeclared.reading next nextModel theta ks us dep rho args e arity range declared framed).
    change(interp(em_cval nextModel)next phi(HoleMonotonicity.consList values rho)(readAt(length args)e)=
      interp(em_cval model)env phi(HoleMonotonicity.consList values base)(readAt(length args)e)).
    rewrite(interp_bounded_ext(em_cval nextModel)next phi(readAt(length args)e)(length args)
      (HoleMonotonicity.consList values rho)(HoleMonotonicity.consList values base)closed agree);exact same.
Qed.
End Frame.
End SourceNestedPinFrame.
Print Assumptions SourceNestedPinFrame.checked.
