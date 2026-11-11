(** The actual nested N2 check, at its preserving universe assignment,
    is connected to a recorded member's frozen
    index telescope, including universe substitution and arbitrary earlier
    values. The explicit parameter count is supplied by container metadata;
    no semantic Pi injectivity or index-agreement oracle is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  LevelCompare OpenTyping SourceFrame CachedStoredFrames NestedIndexSyntax StoredLfpDatum StoredFormerSyntax
  TelescopeAgreement TelescopeInstantiationShape RawTelescopeN2 StoredPreservingDomains HoleMono.
Import ListNotations.
Unset Implicit Arguments.
Module StoredPreservingIndexN2.
Import BlockInstallation BlockPositivity OpenTyping.
Section Agreement.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Theorem member:forall ctx hi m cv caps us args ni ty d,
  m<StoredLfpDatum.members datum->Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)->
  (forall n,ctxFind ctx n=Env_find env n)->
  nestInstType ctx hi(mkNestKey(StoredLfpDatum.member datum m)us args)=ret(ni,ty)->
  Forall(SourceFrame.Frame d)args->forall phi,
  length args=length(StoredLfpDatum.ownParams datum m(UniverseCompare.substFn phi(cv_lparams cv)us))->
  forall rho rho',HoleMonotonicity.AgreeOff(HoleMonotonicity.closedHoles d(ctxNumParams ctx)hi)rho rho'->
  TelescopeAgreement.Equal C M H(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)
    (UniverseCompare.substFn phi(cv_lparams cv)us)
    (HoleMonotonicity.consList(map(fun a=>interp cval env phi rho(readAt d a))args)rho)
    (HoleMonotonicity.consList(map(fun a=>interp cval env phi rho'(readAt d a))args)rho')
    (StoredLfpDatum.indexFields datum m(UniverseCompare.substFn phi(cv_lparams cv)us)).
Proof.
  intros ctx hi m cv caps us args ni ty d bound found lookups run frames phi count rho rho' agree.
  destruct(NestedIndexSyntax.checked ctx hi _ ni ty run)
    as[other[info[s[lookup[arity[params[instantiated rest]]]]]]].
  cbn[keyName keyLevels keyArgs]in lookup,arity,instantiated;rewrite lookups,found in lookup;inversion lookup;subst other info.
  destruct(StoredFormerSyntax.telescope env cval datum syntax m bound)
    as[other[info[stored_lookup[scoped[closed[declared[supported shape]]]]]]].
  rewrite found in stored_lookup;inversion stored_lookup;subst other info.
  destruct(shape(UniverseCompare.substFn phi(cv_lparams cv)us))as[level[telescope universe]].
  apply(StoredPreservingDomains.indices C M H env cval datum syntax m bound(cv_lparams cv)us phi).
  eapply(RawTelescopeN2.indices C M H cval env phi ctx hi
    (mkNestKey(StoredLfpDatum.member datum m)us args)ni ty(instantiateLevels(cv_lparams cv)us(cv_type cv))
    (map(instantiateLevels(cv_lparams cv)us)(StoredLfpDatum.ownParams datum m(UniverseCompare.substFn phi(cv_lparams cv)us)))
    (map(instantiateLevels(cv_lparams cv)us)(StoredLfpDatum.indexFields datum m(UniverseCompare.substFn phi(cv_lparams cv)us)))
    (UniverseCompare.subst(cv_lparams cv)us level)d);[exact run| | |exact instantiated| |exact frames|exact agree].
  - rewrite telescope,TelescopeInstantiationShape.levels,map_app;reflexivity.
  - cbn[keyArgs];rewrite length_map;exact count.
  - apply CachedStoredFrames.closed_levels;[exact closed|].
    pose proof(proj1(SourceFrame.bounded_spec(cv_type cv)0)scoped);lia.
Qed.
End Agreement.
End StoredPreservingIndexN2.
Print Assumptions StoredPreservingIndexN2.member.
