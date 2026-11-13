(** Parameter and universe specialization of actual raw constructor
    fields preserves the retained stored payload fit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono FlatTeleAcc
  StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredFormerLevels StoredConstructorReading StoredConstructorRawFields
  SpecializedTelescopeDomains TelescopeInstantiationShape SourcePreservingLevels NestedFrameCrest CachedStoredFrames FlatConstructorInstall.
Import ListNotations.
Unset Implicit Arguments.
Module StoredGeneratedConstructorFields.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Fields.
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
Lemma levels_fit:forall fs phi ks us rho xs,
  HoleMonotonicity.SpineFit cval env phi rho(map(instantiateLevels ks us)fs)xs<->
  HoleMonotonicity.SpineFit cval env(UniverseCompare.substFn phi ks us)rho fs xs.
Proof.
  induction fs;intros phi ks us rho[|x xs];try reflexivity.
  cbn[map HoleMonotonicity.SpineFit];rewrite SourcePreservingLevels.value by exact congruent;rewrite IHfs;reflexivity.
Qed.
Theorem checked:forall c j cv np nf,StoredConstructorReading.Entry C M H datum env c j cv np nf->
  forall phi us args dep declared fvs res rho base,length args=np->
  (forall a,In a args->Scoped dep a)->
  instPisWith args(instantiateLevels(cv_lparams cv)us(cv_type cv))=Some declared->
  openPisAtFvars nf declared dep=Some(fvs,res)->
  let psi:=UniverseCompare.substFn phi(cv_lparams cv)us in
  let ps:=map(fun a=>interp cval env phi rho(readAt dep a))args in
  StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList ps base)->forall xs,
  HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs))xs <->
  HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (StoredLfpDatum.frame C M H datum psi(HoleMonotonicity.consList ps base)
      (StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList ps base)))
    (StoredLfpDatum.fields datum psi c j)xs.
Proof.
  intros c j cv np nf entry phi us args dep declared fvs res rho base count scopes specialized opened psi ps sat xs.
  destruct(StoredConstructorRawFields.checked C M H env cval datum clause signature syntax levels names c j cv np nf entry
    psi base ps ltac:(unfold ps;rewrite length_map;exact count)sat)
    as[params[body[raw[leaf[paramStrip[fieldStrip fitting]]]]]].
  destruct(InductiveBlocks.stripPis_rebuild _ _ _ _ paramStrip)as[paramCount paramShape].
  destruct(InductiveBlocks.stripPis_rebuild _ _ _ _ fieldStrip)as[fieldCount fieldShape].
  assert(mappedParams:InductiveBlocks.stripPis(length args)(instantiateLevels(cv_lparams cv)us(cv_type cv))=
    Some(map(instantiateLevels(cv_lparams cv)us)params,instantiateLevels(cv_lparams cv)us body)).
  { rewrite <-paramShape,TelescopeInstantiationShape.levels,count,<-paramCount,<-length_map with(f:=instantiateLevels(cv_lparams cv)us).
    apply TelescopeInstantiationShape.prefix. }
  assert(fields:InductiveBlocks.stripPis nf(instantiateLevels(cv_lparams cv)us body)=
    Some(map(instantiateLevels(cv_lparams cv)us)raw,instantiateLevels(cv_lparams cv)us leaf)).
  { rewrite <-fieldShape,TelescopeInstantiationShape.levels,<-fieldCount,<-length_map with(f:=instantiateLevels(cv_lparams cv)us).
    apply TelescopeInstantiationShape.prefix. }
  rewrite(SpecializedTelescopeDomains.closed_specialized_fit cval env phi args
    (instantiateLevels(cv_lparams cv)us(cv_type cv))declared _ _ nf _ _ dep fvs res scopes
    ltac:(rewrite NestedFrameCrest.levels_range;exact(FlatConstructorInstallation.hasFvar_range _
      (StoredConstructorReading.closed C M H datum env c j cv np nf entry)))
    ltac:(rewrite CachedStoredFrames.levels_bound;pose proof(FlatConstructorInstallation.bvarBound_guard _ _
      (StoredConstructorReading.bounded C M H datum env c j cv np nf entry));lia)
    mappedParams fields specialized opened rho base xs).
  rewrite levels_fit;exact(fitting xs).
Qed.
End Fields.
End StoredGeneratedConstructorFields.
Print Assumptions StoredGeneratedConstructorFields.checked.
