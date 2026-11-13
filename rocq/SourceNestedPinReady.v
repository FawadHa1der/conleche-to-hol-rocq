(** An auxiliary pin built from the checked target argument is ready in
    the actual caller context and reads the stored parameter value. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity BlockRecursor
  OpenTyping SourceModelExtension SourceNestedPinFrame SourceClosedSpineContext SourceComparisonValues
  SourceIotaCertificates SourceFrame StoredNestedPins CachedStoredFrames IotaExecution HoleMono.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedPinReady.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping.
Section Ready.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(next:Env)(nextModel:EnvModel next).
Hypothesis extension:SourceModelExtension.Holds env(em_cval model)next(em_cval nextModel).
Theorem checked:forall theta ks us dep gamma rho base args e,
  length gamma=dep->length us=length ks->fvarRange e<=length args->bvarBound e=0->allLevelParamsDefined ks(readAt(length args)e)=true->
  Forall(SourceComparisonValues.Ready next nextModel theta dep gamma rho)args->
  let phi:=Level_substFn theta ks us in
  let values:=map(fun a=>interp(em_cval nextModel)next theta rho(readAt dep a))args in
  let pin:=IotaExecution.instSpine args(length args-1)(instantiateLevels ks us(abstractPrefix(length args)0 e))in
  WellDenoted(em_cval model)env phi(HoleMonotonicity.consList values base)(readAt(length args)e)->
  SourceComparisonValues.Ready next nextModel theta dep gamma rho pin /\
  interp(em_cval nextModel)next theta rho(readAt dep pin)=
    interp(em_cval model)env phi(HoleMonotonicity.consList values base)(readAt(length args)e).
Proof.
  intros theta ks us dep gamma rho base args e depth arity range bound declared ready phi values pin old.
  assert(good:Forall(SourceIotaCertificates.Good next nextModel theta dep gamma rho)args).
  { apply Forall_forall;intros a member;exact(proj1(proj1(Forall_forall _ _)ready a member)). }
  assert(bounded:Forall(fun a=>bvarBound a=0)args).
  { apply Forall_forall;intros a member;exact(proj1(proj2(proj1(proj1(Forall_forall _ _)good a member)))). }
  assert(denoted:Forall(fun a=>WellDenoted(em_cval nextModel)next theta rho(readAt dep a))args).
  { apply Forall_forall;intros a member;exact(proj2(proj1(Forall_forall _ _)ready a member)). }
  destruct(SourceNestedPinFrame.checked env model next nextModel extension theta ks us dep rho base args e
    arity range bound declared bounded denoted old)as[pinDenoted reading].
  split;[split;[|exact pinDenoted]|exact reading].
  destruct(StoredNestedPins.prefix_closed(length args)0 e range ltac:(lia))as[closed pinBound].
  apply SourceClosedSpineContext.checked;[exact depth|rewrite CachedStoredFrames.levels_fvar;exact closed|
    rewrite CachedStoredFrames.levels_bound;exact pinBound|exact good].
Qed.
End Ready.
End SourceNestedPinReady.
Print Assumptions SourceNestedPinReady.checked.
