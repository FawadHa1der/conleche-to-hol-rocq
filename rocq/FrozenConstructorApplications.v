(** Named constructor values are read as their frozen original-model
    assignments. This is the exact value installed by ConstructorBatchInstall;
    applying source-model arguments needs no checker replay or transfer of
    the positivity derivation into the constructor environment. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity OpenTyping HoleMono HoleFrame FlatBlockAccess FlatBlockValues IndexedCtor
  CurriedConstructorInstall ResolvedBlockValues DeclaredValueLevels EnvironmentGrowth GrowingReading.
Import ListNotations.
Unset Implicit Arguments.
Module FrozenConstructorApplications.
Import BlockInstallation BlockPositivity OpenTyping.
Section Application.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval cval':Name->(Name->nat)->V)(env env':Env)(ctx:NestCtx)(isorts:nat->Level)
  (ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)(base:nat->V)(pds:list Expr)
  (m j:nat)(name:Name)(ci:ConstantInfo).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation w phi:=(Level_eval phi(ctxSort ctx)).
Local Abbreviation u phi:=(fun q=>Level_eval phi(isorts q)).
Hypothesis member:m<k.
Hypothesis constructor:j<length(data m).
Hypothesis congr:forall c psi psi',(forall n,psi n=psi' n)->cval c psi=cval c psi'.
Hypothesis declared:DeclaredValueLevels.Support(ctxLps ctx)ctx ids data pds.
Hypothesis sort_declared:Level_allParamsDefined(ctxLps ctx)(ctxSort ctx)=true.
Hypothesis indices_declared:forall q,q<k->Level_allParamsDefined(ctxLps ctx)(isorts q)=true.
Hypothesis found:Env_find env' name=Some ci.
Hypothesis levels:cv_lparams(toConstantVal ci)=ctxLps ctx.
Hypothesis assigned:forall phi,cval' name phi=CurriedConstructorInstallation.curried C M H cval env phi ctx(w phi)(u phi)ids data base pds m j.
Theorem constant_read:forall phi rho,interp cval' env' phi rho(EConst name(map LParam(ctxLps ctx)))=
  CurriedConstructorInstallation.curried C M H cval env phi ctx(w phi)(u phi)ids data base pds m j.
Proof.
  intros phi rho;assert(hj:j<length(FlatBlockAccessibility.fields ctx data m))by(unfold FlatBlockAccessibility.fields;rewrite length_map;exact constructor).
  cbn[interp];rewrite found,levels,assigned.
  rewrite(DeclaredValueLevels.constructor_identity C M H cval env(ctxLps ctx)congr ctx(ctxSort ctx)isorts ids data base pds
    sort_declared indices_declared declared phi m j member hj).
  reflexivity.
Qed.
Theorem applications:forall phi rho ps d xs,nth_error(data m)j=Some d->
  HoleMonotonicity.SpineFit cval env phi base pds ps->
  HoleMonotonicity.SpineFit cval env phi
    (CurriedConstructorInstallation.frameAt C M H cval env phi ctx(w phi)(u phi)ids data(HoleMonotonicity.consList ps base))
    (FlatBlockAccessibility.normalFields ctx d)xs->
  SpineModel.apps(interp cval' env' phi rho(EConst name(map LParam(ctxLps ctx))))(ps++xs)=IndexedConstructors.injection C M(w phi)j xs.
Proof.
  intros phi rho ps d xs hd hp hx;unfold ST;rewrite constant_read,SpineModel.apps_append,
    (CurriedConstructorInstallation.curried_app C M H cval env phi ctx(w phi)(u phi)ids data base pds m j ps hp).
  apply(AcceptedInductiveValues.constructor_app C M H cval env phi ctx(w phi)(u phi)ids(HoleMonotonicity.consList ps base)data).
  assert(hf:nth_error(FlatBlockAccessibility.fields ctx data m)j=Some(FlatBlockAccessibility.normalFields ctx d)).
  { unfold FlatBlockAccessibility.fields;rewrite nth_error_map,hd;reflexivity. }
  rewrite(nth_error_nth _ _ []hf);exact hx.
Qed.
End Application.
End FrozenConstructorApplications.
Print Assumptions FrozenConstructorApplications.applications.
