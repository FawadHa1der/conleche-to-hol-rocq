(** Actual universe/parameter specialization and field opening preserve
    the original constructor index vector, before its tuple encoding. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono FlatTeleAcc
  StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredFormerLevels StoredConstructorReading StoredConstructorRawResults
  ParameterResultReading TelescopeInstantiationShape SourcePreservingLevels NestedFrameCrest CachedStoredFrames FlatConstructorInstall PropReadLevels.
Import ListNotations.
Unset Implicit Arguments.
Module StoredGeneratedConstructorResults.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Results.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis congruent:forall n phi psi,(forall p,phi p=psi p)->cval n phi=cval n psi.
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis levels:StoredFormerLevels.Holds env cval datum.
Hypothesis names:length(StoredLfpDatum.names datum)=StoredLfpDatum.members datum.
Theorem checked:forall c j cv np nf,StoredConstructorReading.Entry C M H datum env c j cv np nf->
  forall raw leaf name rawUs,InductiveBlocks.stripPis(np+nf)(cv_type cv)=Some(raw,leaf)->getAppFn leaf=EConst name rawUs->
  forall phi us args dep declared fvs res rho base,length args=np->
  (forall a,In a args->Scoped dep a)->
  instPisWith args(instantiateLevels(cv_lparams cv)us(cv_type cv))=Some declared->
  openPisAtFvars nf declared dep=Some(fvs,res)->
  let psi:=UniverseCompare.substFn phi(cv_lparams cv)us in
  let ps:=map(fun a=>interp cval env phi rho(readAt dep a))args in
  StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList ps base)->forall xs,length xs=nf->
  map(fun a=>interp cval env phi(HoleMonotonicity.consList xs rho)(readAt(dep+nf)a))(skipn np(getAppArgs res))=
  map(interp(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (HoleMonotonicity.consList xs(StoredLfpDatum.frame C M H datum psi(HoleMonotonicity.consList ps base)
      (StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList ps base)))))
    (StoredLfpDatum.resultIndices datum psi c j).
Proof.
  intros c j cv np nf entry raw leaf name rawUs strip head phi us args dep declared fvs res rho base count scopes specialized opened psi ps sat xs size.
  destruct(InductiveBlocks.stripPis_rebuild _ _ _ _ strip)as[rawCount rawShape].
  assert(mapped:InductiveBlocks.stripPis(length args+nf)(instantiateLevels(cv_lparams cv)us(cv_type cv))=
    Some(map(instantiateLevels(cv_lparams cv)us)raw,instantiateLevels(cv_lparams cv)us leaf)).
  { rewrite count,<-rawShape,TelescopeInstantiationShape.levels,<-rawCount,<-length_map with(f:=instantiateLevels(cv_lparams cv)us).
    apply TelescopeInstantiationShape.prefix. }
  pose proof(ParameterResultReading.declared_indices cval env phi args(instantiateLevels(cv_lparams cv)us(cv_type cv))declared nf
    (map(instantiateLevels(cv_lparams cv)us)raw)(instantiateLevels(cv_lparams cv)us leaf)dep fvs res name
    (map(UniverseCompare.subst(cv_lparams cv)us)rawUs)scopes
    ltac:(rewrite NestedFrameCrest.levels_range;exact(FlatConstructorInstallation.hasFvar_range _
      (StoredConstructorReading.closed C M H datum env c j cv np nf entry)))
    ltac:(rewrite CachedStoredFrames.levels_bound;pose proof(FlatConstructorInstallation.bvarBound_guard _ _
      (StoredConstructorReading.bounded C M H datum env c j cv np nf entry));lia)
    mapped ltac:(rewrite PropReadLevels.head,head;reflexivity)specialized opened xs rho base size)as rawReading.
  rewrite count in rawReading;rewrite rawReading,PropReadLevels.args,skipn_map,map_map.
  transitivity(map(interp cval env psi(HoleMonotonicity.consList xs(HoleMonotonicity.consList ps base)))(skipn np(getAppArgs leaf))).
  - apply map_ext;intro a;exact(SourcePreservingLevels.value cval env congruent phi(cv_lparams cv)us a _).
  - exact(StoredConstructorRawResults.checked C M H env cval datum clause signature syntax levels names c j cv np nf entry
      raw leaf name rawUs strip head psi base ps ltac:(unfold ps;rewrite length_map;exact count)sat xs size).
Qed.
End Results.
End StoredGeneratedConstructorResults.
Print Assumptions StoredGeneratedConstructorResults.checked.
