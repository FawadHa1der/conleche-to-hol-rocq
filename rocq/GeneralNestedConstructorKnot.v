(** Actual six-slot checker semantics after full nested constructor insertion over
    arbitrary previously installed data and projection tables. Existing
    recursor/projection contracts are preserved; the new unitlike carriers
    and active nullary eta case come from accepted constructor checks.
    The accepted nested tree supplies unit-carrier facts. No flat-positivity
    or own-target restriction is used. Recursor and new table installation
    follow this stage. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockParts BlockInstall BlockPositivity CoreKnot NestedRootData NestedSemanticData FormerCheckFacts FormerLookupFacts
  AcceptedBlockMetadata AcceptedIndexBounds AcceptedMotiveRange ConstructedFormerStage CurriedFormerInstall
  SourceScopes SourceProjectionFrames CachedStoredFrames CachedIotaFrames SourceUnitlikeFormer UnitlikeIndexShape NamedUnitlikeFormer SourceUnitCertificate BlockHoleFacts EnvironmentGrowth TemporarySyntaxScopes BlockProjectionScopes NestedConstructedUnitTypes SourceKnot SourceClaims CoreCertificates CoreReduction SourceUnitKnot SourceServices SourcePartialInvariant SourcePartialKnot SourceBasisRestrictions SourceBasisEnvironment SourceBasisFacts SourceOrdinaryShape NatEquationInvariant NatWfInvariant CachedPartialScopes BasisRecursorDispatch TemporaryBasisFacts UnitTypeInvariant ProjectionPoint FlatConstructorInstall SourceInstalledInvariant SourceInstalledKnot SourceTemporaryData SourceDataInvariant SourceModelExtension SourceRecursorEvidence SourceProjectionTypes SourceProjectionFields SourceEtaValues SourceActiveEta SourceActiveKnot ConstructorActiveEta ConstructorBasisFacts NullaryEtaMetadata SourceProjectionInvariant.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralNestedConstructorKnot.
Import BlockInstallation BlockPositivity CoreKnot.
Section Model.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Variables(env0 env1:Env)(model0:EnvModel env0)(mode:CheckMode)(fuel:nat)
  (sourceNp:nat)(sourceDecl:list ConstantInfo)(rawp p:InductiveBlocks.BlockShape)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr)
  (ctors:list(list(ConstantVal*nat)))(dss:list(list NestedRootData.Datum))(sorts:list(list(list Level)))
  (indexRows:list(list Level)).
Local Abbreviation ops:=(opsAt mode fuel).
Local Abbreviation data:=(NestedSemanticData.table dss).
Hypothesis shape_run:InductiveBlocks.blockShape sourceNp sourceDecl=Some rawp.
Hypothesis accepted:checkBlockInds ops env0 rawp(InductiveBlocks.blockRawRec rawp)=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis old:SourceInstalledInvariant.Holds C M H env0 model0.
Hypothesis verified:verifiedChecks mode=true.
Definition types:=SourceServices.checked_type env0 model0(pureKnot mode fuel)
  (fun phi=>SourceInstalledInvariant.core C M H env0 model0 old phi fuel mode verified).
Definition model1:EnvModel env1:=ConstructedFormerStage.model C M H env0 env1 model0 ops rawp p(InductiveBlocks.blockRawRec rawp)cvs ctx holes
  indexRows data accepted context_run unique types.
Local Abbreviation cval1:=(em_cval model1).
Hypothesis groups_run:checkBlockCtors ops env1 env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret(ctors,sorts).
Hypothesis alignment:Forall2(Forall2(NestedRootData.Matches ops env1 ctx holes))ctors dss.
Local Definition scopes0:=SourceInstalledInvariant.scoped C M H env0 model0 old.
Local Definition rules0:=SourceInstalledInvariant.rules C M H env0 model0 old.
Local Definition rhs0:=SourceInstalledInvariant.rhs C M H env0 model0 old.
Local Definition tableScopes0:=SourceInstalledInvariant.table_scope C M H env0 model0 old.
Local Definition data0:=SourceInstalledInvariant.data C M H env0 model0 old.
Lemma growth:EnvironmentGrowth.Grows env0(em_cval model0)env1 cval1.
Proof. exact(ConstructedFormerStage.growth C M H env0 env1 model0 ops rawp p(InductiveBlocks.blockRawRec rawp)cvs ctx holes indexRows data accepted context_run unique types). Qed.
Lemma whole1:SourceBasisFacts.Whole env1.
Proof.
  apply(TemporaryBasisFacts.whole ops env0 env1 rawp p(InductiveBlocks.blockRawRec rawp)cvs accepted).
  exact(SourceInstalledInvariant.whole C M H env0 model0 old).
Qed.
Lemma dependency1:SourceBasisFacts.Loaded env1 BasisQuot->SourceBasisFacts.Loaded env1 BasisEq.
Proof.
  apply(TemporaryBasisFacts.dependency ops env0 env1 rawp p(InductiveBlocks.blockRawRec rawp)cvs accepted).
  exact(SourceInstalledInvariant.dependency C M H env0 model0 old).
Qed.
Lemma agreement1:forall c ci,Env_find env1 c=Some ci->Env_find SourceBasisEnvironment.env c=Some ci->forall phi,
  cval1 c phi=em_cval(@SourceBasisEnvironment.model V C M H)c phi.
Proof.
  apply(TemporaryBasisFacts.agreement ops env0 env1 rawp p(InductiveBlocks.blockRawRec rawp)cvs accepted(em_cval model0)cval1 growth).
  exact(SourceInstalledInvariant.agreement C M H env0 model0 old).
Qed.
Lemma recursors1:SourceRecursorEvidence.Holds env1 cval1.
Proof.
  apply(SourceRecursorEvidence.extend env0(em_cval model0)env1 cval1
    (SourceModelExtension.grows _ _ _ _ growth)(SourceInstalledInvariant.recursors C M H env0 model0 old)).
  intros name cv mi rp rules hf hr;rewrite(TemporarySyntaxScopes.output _ _ _ _ _ _ _ accepted)in hr.
  apply TemporarySyntaxScopes.recursor_back in hr;rewrite hf in hr;discriminate.
Qed.
Lemma projection_types1:SourceProjectionTypes.Holds env1 cval1.
Proof.
  apply(SourceTemporaryData.projection_types env0 env1(em_cval model0)cval1 growth).
  - exact(SourceDataInvariant.table_presence _ _ data0).
  - exact(SourceDataInvariant.projection_types _ _ data0).
Qed.
Lemma projection_fields1:SourceProjectionFields.Holds env1 cval1.
Proof.
  apply(SourceTemporaryData.projection_fields env0 env1(em_cval model0)cval1 growth).
  - exact(SourceDataInvariant.table_presence _ _ data0).
  - exact(SourceDataInvariant.projection_constructors _ _ data0).
  - exact(SourceDataInvariant.projection_fields _ _ data0).
Qed.
Lemma eta1:SourceEtaValues.Holds env1 cval1.
Proof.
  exact(SourceTemporaryData.eta ops env0 env1(em_cval model0)cval1 rawp p(InductiveBlocks.blockRawRec rawp)cvs ctx holes ctors sorts
    accepted context_run unique groups_run growth(SourceDataInvariant.eta_values _ _ data0)).
Qed.
Lemma structural1:NatEquationInvariant.Certified env1 cval1.
Proof.
  apply(NatEquationInvariant.conservative env0 model0 env1 model1 growth).
  - intros c hc hs;exact(TemporaryBasisFacts.native ops env0 env1 rawp p(InductiveBlocks.blockRawRec rawp)cvs accepted c hs).
  - exact(SourceInstalledInvariant.structural C M H env0 model0 old).
Qed.
Lemma wf1:NatWfInvariant.Certified env1 cval1.
Proof.
  apply(NatWfInvariant.conservative env0 model0 env1 model1 growth).
  - intros c hc hs;exact(TemporaryBasisFacts.native ops env0 env1 rawp p(InductiveBlocks.blockRawRec rawp)cvs accepted c hs).
  - exact(SourceInstalledInvariant.wf C M H env0 model0 old).
Qed.
Lemma units1:SourceUnitCertificate.UnitTypes env1 cval1.
Proof.
  exact(NestedConstructedUnitTypes.installed C M H env0 env1 model0 mode fuel sourceNp sourceDecl rawp p cvs ctx holes
    ctors dss sorts indexRows shape_run accepted context_run unique types groups_run alignment scopes0 rules0 rhs0 tableScopes0
    (SourceDataInvariant.unit_types _ _ data0)).
Qed.
Definition env2:=InductiveBlocks.consBlockCtors(ctxNumParams ctx)ctors env1.
Variable model2:EnvModel env2.
Hypothesis growth12:EnvironmentGrowth.Grows env1 cval1 env2(em_cval model2).
Hypothesis installed:forall m cs,nth_error ctors m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
  Env_find env2(cv_name cv)=Some(CICtor cv(ctxNumParams ctx)nf).
Lemma scopes2:SourceScopes.Scoped env2.
Proof.
  eapply ConstructorBasisFacts.scopes;[exact groups_run|].
  exact(TemporarySyntaxScopes.scopes ops env0 env1 rawp p(InductiveBlocks.blockRawRec rawp)cvs accepted scopes0).
Qed.
Lemma total_growth:EnvironmentGrowth.Grows env0(em_cval model0)env2(em_cval model2).
Proof. exact(EnvironmentGrowth.grows_trans growth growth12). Qed.
Lemma projection_scope2:SourceProjectionFrames.Scoped env2.
Proof.
  assert(hsc:BlockProjectionScopes.Scoped env2).
  { apply(BlockProjectionScopes.same_tables env0 env2);[|exact tableScopes0].
    unfold env2;rewrite InductiveBlocks.consBlockCtors_tables,(TemporarySyntaxScopes.output _ _ _ _ _ _ _ accepted),TemporarySyntaxScopes.tables;reflexivity. }
  intros n i entry hf;destruct(BlockProjectionScopes.projection env2 hsc n i entry hf)as[hc[hl hb]].
  split;[exact hc|exact(FlatConstructorInstallation.bvarBound_guard _ _ hb)].
Qed.
Lemma projection_types2:SourceProjectionTypes.Holds env2(em_cval model2).
Proof.
  apply(SourceProjectionInvariant.types env0(em_cval model0)env2(em_cval model2)(SourceModelExtension.grows _ _ _ _ total_growth)).
  - intros n i entry hf;rewrite(proj2(SourceTemporaryData.tables _ _ _ _ total_growth(SourceDataInvariant.table_presence _ _ data0))n i)in hf;exact hf.
  - exact(SourceDataInvariant.projection_types _ _ data0).
Qed.
Lemma projection_fields2:SourceProjectionFields.Holds env2(em_cval model2).
Proof.
  apply(SourceProjectionInvariant.fields env0(em_cval model0)env2(em_cval model2)(SourceModelExtension.grows _ _ _ _ total_growth)).
  - intros n i entry hf;rewrite(proj2(SourceTemporaryData.tables _ _ _ _ total_growth(SourceDataInvariant.table_presence _ _ data0))n i)in hf;exact hf.
  - exact(SourceDataInvariant.projection_constructors _ _ data0).
  - exact(SourceDataInvariant.projection_fields _ _ data0).
Qed.
Lemma whole2:SourceBasisFacts.Whole env2.
Proof. eapply ConstructorBasisFacts.whole;[exact groups_run|exact whole1]. Qed.
Lemma dependency2:SourceBasisFacts.Loaded env2 BasisQuot->SourceBasisFacts.Loaded env2 BasisEq.
Proof. eapply ConstructorBasisFacts.dependency;[exact groups_run|exact dependency1]. Qed.
Lemma agreement2:forall c ci,Env_find env2 c=Some ci->Env_find SourceBasisEnvironment.env c=Some ci->forall phi,
  em_cval model2 c phi=em_cval(@SourceBasisEnvironment.model V C M H)c phi.
Proof. eapply ConstructorBasisFacts.agreement;[exact groups_run|exact growth12|exact agreement1]. Qed.
Lemma recursors2:SourceRecursorEvidence.Holds env2(em_cval model2).
Proof.
  apply(SourceRecursorEvidence.extend env1 cval1 env2(em_cval model2)(SourceModelExtension.grows _ _ _ _ growth12)recursors1).
  intros name cv mi rp rules hf hr.
  pose proof(ConstructorBasisFacts.block_back ctors(ctxNumParams ctx)env1 name(CIRec cv mi rp rules)I hr)as hh;rewrite hf in hh;discriminate.
Qed.
Lemma structural2:NatEquationInvariant.Certified env2(em_cval model2).
Proof.
  apply(NatEquationInvariant.conservative env1 model1 env2 model2 growth12).
  - intros c hc hs;exact(ConstructorBasisFacts.native env1 ctors(ctxNumParams ctx)c hs).
  - exact structural1.
Qed.
Lemma wf2:NatWfInvariant.Certified env2(em_cval model2).
Proof.
  apply(NatWfInvariant.conservative env1 model1 env2 model2 growth12).
  - intros c hc hs;exact(ConstructorBasisFacts.native env1 ctors(ctxNumParams ctx)c hs).
  - exact wf1.
Qed.
Lemma units2:SourceUnitCertificate.UnitTypes env2(em_cval model2).
Proof.
  apply(UnitTypeInvariant.grows env1 cval1 env2(em_cval model2)growth12).
  - intros n cv caps hf;exact(NullaryEtaMetadata.block_back ctors(ctxNumParams ctx)env1 n cv caps hf).
  - exact units1.
Qed.
Lemma eta2:SourceActiveEta.Values env2(em_cval model2).
Proof.
  exact(ConstructorActiveEta.values ops env0 env1(em_cval model0)sourceNp sourceDecl rawp p(InductiveBlocks.blockRawRec rawp)cvs ctx holes ctors sorts
    shape_run accepted context_run unique groups_run model2 total_growth installed
    (SourceDataInvariant.table_presence _ _ data0)(SourceDataInvariant.eta_targets _ _ data0)(SourceDataInvariant.eta_values _ _ data0)units2).
Qed.
Theorem sound:forall phi mode' fuel',verifiedChecks mode'=true->SourceKnot.Sound env2 model2 phi(pureKnot mode' fuel').
Proof.
  intros phi mode' fuel' hv;apply(@SourceActiveKnot.sound V ST(@from_core V C M H)env2 model2 phi).
  - exact scopes2.
  - exact structural2.
  - exact wf2.
  - exact(SourcePartialKnot.nat_capability env2 whole2).
  - exact projection_scope2.
  - exact projection_types2.
  - exact projection_fields2.
  - exact eta2.
  - exact(SourceRecursorEvidence.reduction env2 model2 recursors2 phi).
  - exact units2.
  - exact hv.
Qed.
End Model.
End GeneralNestedConstructorKnot.
Print Assumptions GeneralNestedConstructorKnot.sound.
