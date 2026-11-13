(** A future constructor instance with the actually compared declared
    universe values computes its stored injection on the fitted payload. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockHoleFacts FormerCheckFacts ConstructorGroupFacts OpenTyping OpenSyntaxFacts
  HoleMono SpineModel StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredFormerLevels
  StoredConstructorReading StoredConstructorRawFields SourceModelContext SourceModelExtension
  FittedSpine FittedParameterEquality SourceTelescopeExtension ContainerCtorLookup.
From ConLeche Require Import SourceTelescopeFrames SourceFrame SourceConstants SourceLevelSupport CertifiedTelescopeFields SourceComparisonValues.
From ConLeche Require Import StoredConstructorApplication UniverseRuleReading SourceLevelSupport SourceSpines.
Import ListNotations.
Unset Implicit Arguments.
Module StoredRuntimeConstructorApplication.
Import BlockInstallation BlockPositivity.
Section Slots.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(datum:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis levels:StoredFormerLevels.Holds env cval datum.
Hypothesis names:length(StoredLfpDatum.names datum)=StoredLfpDatum.members datum.
Variables(next:Env)(nextModel:EnvModel next).
Hypothesis extension:SourceModelExtension.Holds env cval next(em_cval nextModel).
Theorem head:forall cv np nf,Env_find env(cv_name cv)=Some(CICtor cv np nf)->
  forall theta us psi rho base,
  (forall n,In n(cv_lparams cv)->Level_substFn theta(cv_lparams cv)us n=psi n)->
  interp(em_cval nextModel)next theta rho(EConst(cv_name cv)us)=
  interp cval env psi base(EConst(cv_name cv)(map LParam(cv_lparams cv))).
Proof.
  intros cv np nf found theta us psi rho base agree.
  pose proof(SourceModelExtension.lookup _ _ _ _ extension _ _ found)as futureFound.
  cbn[interp];rewrite found,futureFound;cbn[toConstantVal].
  rewrite(SourceModelExtension.leaf _ _ _ _ extension _ _ found).
  apply(em_cval_congr model);intro n.
  rewrite <-(UniverseRuleReading.restricted_identity theta(cv_lparams cv)us n).
  exact(SourceLevelSupport.restrict_congr _ _ _ agree n).
Qed.
Theorem checked:forall c j cv np nf,StoredConstructorReading.Entry C M H datum env c j cv np nf->
  c<StoredLfpDatum.members datum->j<StoredLfpDatum.constructorCount datum c->
  forall psi base ps fs,length ps=np->
  StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList ps base)->
  HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (StoredLfpDatum.frame C M H datum psi(HoleMonotonicity.consList ps base)
      (StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList ps base)))
    (StoredLfpDatum.fields datum psi c j)fs->
  forall theta us rho dep args,
  (forall n,In n(cv_lparams cv)->Level_substFn theta(cv_lparams cv)us n=psi n)->
  map(fun a=>interp(em_cval nextModel)next theta rho(OpenTyping.readAt dep a))args=ps++fs->
  interp(em_cval nextModel)next theta rho(OpenTyping.readAt dep(mkAppN(EConst(cv_name cv)us)args))=
    StoredLfpDatum.injection datum psi c j fs.
Proof.
  intros c j cv np nf entry member selected psi base ps fs count parameters payload theta us rho dep args agree values.
  pose proof(StoredConstructorReading.lookup C M H datum env c j cv np nf entry)as lookup.
  pose proof(ContainerCtorLookup.found_name env _ _ lookup)as named;
    change(cv_name cv=StoredLfpDatum.constructorName datum c j)in named.
  assert(found:Env_find env(cv_name cv)=Some(CICtor cv np nf))by(rewrite named;exact lookup).
  rewrite SourceSpines.reading,SpineModel.interp_apps,map_map.
  change(SpineModel.apps(interp(em_cval nextModel)next theta rho(EConst(cv_name cv)us))
    (map(fun a=>interp(em_cval nextModel)next theta rho(OpenTyping.readAt dep a))args)=StoredLfpDatum.injection datum psi c j fs).
  rewrite(head cv np nf found theta us psi rho base agree),values.
  exact(StoredConstructorApplication.checked C M H env cval datum(em_cval_congr model)clause signature syntax levels names
    c j cv np nf entry member selected psi base ps fs count parameters payload base).
Qed.
End Slots.
End StoredRuntimeConstructorApplication.
Print Assumptions StoredRuntimeConstructorApplication.checked.
