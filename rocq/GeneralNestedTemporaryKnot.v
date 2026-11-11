(** Complete six-slot source checker semantics in the actually constructed
    temporary former model, starting with the persistent general installed invariant.
    Constructor checks and complete nested datum alignment are actual run evidence;
    all recursive checker capabilities and checked-type services are derived.
    This is the temporary stage, before general constructors and recursors
    enter the environment, not a general final-block installation theorem. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockParts BlockInstall BlockPositivity CoreKnot NestedRootData NestedSemanticData FlatBlockAccess FormerCheckFacts FormerLookupFacts
  AcceptedBlockMetadata AcceptedIndexBounds AcceptedMotiveRange ConstructedFormerStage CurriedFormerInstall
  SourceScopes SourceProjectionFrames CachedStoredFrames CachedIotaFrames SourceUnitlikeFormer UnitlikeIndexShape NamedUnitlikeFormer SourceUnitCertificate BlockHoleFacts EnvironmentGrowth TemporarySyntaxScopes BlockProjectionScopes NestedConstructedUnitTypes SourceKnot SourceClaims CoreCertificates CoreReduction SourceUnitKnot SourceServices SourcePartialInvariant SourcePartialKnot SourceBasisRestrictions SourceBasisEnvironment SourceBasisFacts SourceOrdinaryShape NatEquationInvariant NatWfInvariant CachedPartialScopes BasisRecursorDispatch TemporaryBasisFacts UnitTypeInvariant ProjectionPoint SourceInstalledInvariant SourceInstalledKnot SourceTemporaryData SourceDataInvariant SourceModelExtension SourceRecursorEvidence SourceProjectionTypes SourceProjectionFields SourceEtaValues.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralNestedTemporaryKnot.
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
Theorem sound:forall phi mode' fuel',verifiedChecks mode'=true->SourceKnot.Sound env1 model1 phi(pureKnot mode' fuel').
Proof.
  intros phi mode' fuel' hv;apply(@SourceInstalledKnot.sound V ST(@from_core V C M H)env1 model1 phi).
  - exact(TemporarySyntaxScopes.scopes ops env0 env1 rawp p(InductiveBlocks.blockRawRec rawp)cvs accepted scopes0).
  - exact structural1.
  - exact wf1.
  - exact(SourcePartialKnot.nat_capability env1 whole1).
  - exact(TemporarySyntaxScopes.projections ops env0 env1 rawp p(InductiveBlocks.blockRawRec rawp)cvs accepted tableScopes0).
  - exact projection_types1.
  - exact projection_fields1.
  - exact eta1.
  - exact(SourceRecursorEvidence.reduction env1 model1 recursors1 phi).
  - exact units1.
  - exact hv.
Qed.

End Model.
End GeneralNestedTemporaryKnot.
Print Assumptions GeneralNestedTemporaryKnot.sound.
