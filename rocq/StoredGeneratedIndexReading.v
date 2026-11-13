(** Generated index binders read the selected stored member's frozen
    telescope. The proof follows actual level specialization and parameter
    substitution, without inverting a proof-irrelevant product value. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockRecursor OpenTyping FlatPosMono HoleMono FlatTeleAcc RecursiveHypothesis
  StoredLfpDatum StoredFormerSyntax StoredSyntaxDomains StoredPreservingTelescope NestedFrozenLevels
  GeneratedMotiveReading GeneratedMajorReading SpecializedTelescopeReading TelescopeInstantiationShape
  NestedFrameCrest CachedStoredFrames FlatConstructorInstall.
Import ListNotations.
Unset Implicit Arguments.
Module StoredGeneratedIndexReading.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping FlatPositivityMono.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Variables(m:nat)(cv:ConstantVal)(caps:IndCaps)(g:ClassGen)(c dep:nat)(fvs:list Expr)(major:Expr)
  (phi:Name->nat)(us:list Level).
Hypothesis member:m<StoredLfpDatum.members datum.
Hypothesis found:Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps).
Hypothesis opened:genMajor g c dep=Some(fvs,major).
Hypothesis former:nth c(genFormerTys g)defaultExpr=instantiateLevels(cv_lparams cv)us(cv_type cv).
Local Abbreviation psi:=(UniverseCompare.substFn phi(cv_lparams cv)us).
Local Abbreviation ids:=(StoredLfpDatum.indexFields datum m psi).
Local Abbreviation args:=(majorArgs(nth c(genClasses g)defaultMajor)).
Hypothesis parameter_count:length args=length(StoredLfpDatum.params datum psi).
Hypothesis index_count:majorNumIndices(nth c(genClasses g)defaultMajor)=length ids.
Hypothesis scopes:forall a,In a args->Scoped dep a.
Local Abbreviation mapped:=(map(instantiateLevels(cv_lparams cv)us)ids).
Local Abbreviation parameters:=(map(instantiateLevels(cv_lparams cv)us)(StoredLfpDatum.ownParams datum m psi)).
Lemma parts:exists body leaf,
  InductiveBlocks.stripPis(length args)(nth c(genFormerTys g)defaultExpr)=Some(parameters,body) /\
  InductiveBlocks.stripPis(majorNumIndices(nth c(genClasses g)defaultMajor))body=Some(mapped,leaf) /\
  fvarRange(nth c(genFormerTys g)defaultExpr)=0 /\bvarBound(nth c(genFormerTys g)defaultExpr)=0.
Proof.
  destruct(StoredFormerSyntax.telescope env cval datum syntax m member)
    as[other[info[lookup[bounded[closed[declared[supported shape]]]]]]].
  rewrite found in lookup;inversion lookup;subst other info.
  destruct(shape psi)as[sort[telescope level]].
  exists(InductiveBlocks.mkPis mapped(instantiateLevels(cv_lparams cv)us(ESort sort))),
    (instantiateLevels(cv_lparams cv)us(ESort sort));split.
  - rewrite former,telescope,TelescopeInstantiationShape.levels,map_app,TelescopeInstantiationShape.append.
    replace(length args)with(length parameters).
    + apply TelescopeInstantiationShape.prefix.
    + change(length(map(instantiateLevels(cv_lparams cv)us)(StoredLfpDatum.ownParams datum m psi))=length args).
      rewrite length_map,(StoredLfpDatum.parameter_length C M H datum cval clause m member psi).
      symmetry;exact parameter_count.
  - split.
    + rewrite index_count;replace(length ids)with(length mapped)by(apply length_map).
      apply TelescopeInstantiationShape.prefix.
    + rewrite former,NestedFrameCrest.levels_range,CachedStoredFrames.levels_bound;split.
      * exact(FlatConstructorInstallation.hasFvar_range _ closed).
      * pose proof(FlatConstructorInstallation.bvarBound_guard _ _ bounded);lia.
Qed.
Lemma support:Forall(fun e=>constsResolve(StoredLfpDatum.frozenEnv datum)e=true)ids.
Proof.
  pose proof(StoredSyntaxDomains.support env cval datum syntax m member psi)as all.
  apply Forall_app in all;exact(proj2 all).
Qed.
Theorem fits:forall rho base ys,
  HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs))ys<->
  HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (HoleMonotonicity.consList(GeneratedMajorReading.parameterValues C M H cval env phi g c dep rho)base)ids ys.
Proof.
  intros rho base ys;destruct parts as[body[leaf[params[indices[free bound]]]]].
  unfold ST;rewrite(GeneratedMajorReading.index_fits C M H cval env phi g c dep fvs major opened scopes free bound
    parameters body mapped leaf params indices rho base ys).
  exact(NestedFrozenLevels.fits(StoredLfpDatum.frozenEnv datum)(StoredLfpDatum.frozenValues datum)env cval
    (StoredFormerSyntax.frozen env cval datum syntax)(StoredFormerSyntax.levels env cval datum syntax)
    ids support phi(cv_lparams cv)us _ ys).
Qed.
Theorem types:forall rho base tail tail',
  (forall ys,HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (HoleMonotonicity.consList(GeneratedMajorReading.parameterValues C M H cval env phi g c dep rho)base)ids ys->tail ys=tail' ys)->
  RecursiveHypothesis.piArgs C M H cval env phi rho(FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs))tail=
  RecursiveHypothesis.piArgs C M H(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (HoleMonotonicity.consList(GeneratedMajorReading.parameterValues C M H cval env phi g c dep rho)base)ids tail'.
Proof.
  intros rho base tail tail' equal;destruct parts as[body[leaf[params[indices[free bound]]]]].
  destruct(GeneratedMotiveReading.genMajor_parts _ _ _ _ _ opened)as[rest[last[specialized[op majorValue]]]].
  pose proof(SpecializedTelescopeReading.closed_specialized_read cval env phi args
    (nth c(genFormerTys g)defaultExpr)rest parameters body _ mapped leaf dep fvs last
    scopes free bound params indices specialized op rho base)as reading.
  etransitivity.
  - apply(SpecializedTelescopeReading.types C M H cval env phi _ _ _ _ reading);intros ys fit.
    apply equal;apply(NestedFrozenLevels.fits(StoredLfpDatum.frozenEnv datum)(StoredLfpDatum.frozenValues datum)env cval
      (StoredFormerSyntax.frozen env cval datum syntax)(StoredFormerSyntax.levels env cval datum syntax)
      ids support phi(cv_lparams cv)us);exact fit.
  - apply(StoredPreservingTelescope.indices C M H env cval datum syntax m member).
Qed.
End Reading.
End StoredGeneratedIndexReading.
Print Assumptions StoredGeneratedIndexReading.fits.
Print Assumptions StoredGeneratedIndexReading.types.
