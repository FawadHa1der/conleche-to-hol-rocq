(** Complete actual six-slot checker semantics after constructor insertion.
    The constructed former model supplies unitlike carriers; accepted raw
    constructor signatures discharge nullary structure eta. Existing basis
    recursors and native operations persist by conservative model growth.
    This stage still precedes general recursor and projection installation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockParts BlockInstall BlockPositivity CoreKnot CtorDataExtraction FlatBlockAccess FormerCheckFacts FormerLookupFacts
  AcceptedBlockMetadata AcceptedIndexBounds AcceptedMotiveRange ConstructedFormerStage CurriedFormerInstall
  SourceScopes SourceProjectionFrames CachedStoredFrames CachedIotaFrames SourceUnitlikeFormer UnitlikeIndexShape NamedUnitlikeFormer SourceUnitCertificate BlockHoleFacts EnvironmentGrowth TemporarySyntaxScopes BlockProjectionScopes ConstructedUnitTypes SourceKnot SourceClaims CoreCertificates CoreReduction SourceUnitKnot SourceServices SourceStructureKnot ConstructorBasisFacts NullaryEtaMetadata SourceNullaryEta SourcePartialInvariant SourcePartialKnot SourceBasisRestrictions SourceBasisEnvironment SourceBasisFacts SourceOrdinaryShape NatEquationInvariant NatWfInvariant CachedPartialScopes BasisRecursorDispatch TemporaryBasisFacts UnitTypeInvariant ProjectionPoint.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructedConstructorKnot.
Import BlockInstallation BlockPositivity CoreKnot.
Module B:=InductiveBlocks.
Module FB:=FlatBlockAccessibility.
Section Model.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Variables(env0 env1:Env)(model0:EnvModel env0)(mode:CheckMode)(fuel:nat)
  (sourceNp:nat)(sourceDecl:list ConstantInfo)(rawp p:B.BlockShape)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr)
  (ctors:list(list(ConstantVal*nat)))(outs:list(list(list NestFieldKind*Expr)))(dss:list(list FB.CtorDatum))(sorts:list(list(list Level)))
  (indexRows:list(list Level)).
Local Abbreviation ops:=(opsAt mode fuel).
Local Abbreviation data:=(fun m=>nth m dss[]).
Hypothesis shape_run:B.blockShape sourceNp sourceDecl=Some rawp.
Hypothesis accepted:checkBlockInds ops env0 rawp(B.blockRawRec rawp)=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis old:SourcePartialInvariant.Holds C M H env0 model0.
Hypothesis verified:verifiedChecks mode=true.
Definition types:=SourceServices.checked_type env0 model0(pureKnot mode fuel)
  (fun phi=>SourcePartialInvariant.core C M H env0 model0 old phi fuel mode verified).
Definition model1:EnvModel env1:=ConstructedFormerStage.model C M H env0 env1 model0 ops rawp p(B.blockRawRec rawp)cvs ctx holes
  indexRows data accepted context_run unique types.
Local Abbreviation cval1:=(em_cval model1).
Hypothesis groups_run:checkBlockCtors ops env1 env1 p(combine(B.bs_members p)cvs)=ret(ctors,sorts).
Hypothesis alignment:ConstructorDataExtraction.ListTriple
  (ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env1 ctx holes))ctors outs dss.
Local Definition scopes0:=SourcePartialInvariant.scoped C M H env0 model0 old.
Local Definition shape0:=SourcePartialInvariant.shape C M H env0 model0 old.
Local Definition rules0:=CachedPartialScopes.rules env0 shape0.
Local Definition rhs0:=CachedPartialScopes.rhs env0 shape0.
Lemma tables1:env_tables env1=[].
Proof.
  rewrite(TemporarySyntaxScopes.output ops env0 env1 rawp p(B.blockRawRec rawp)cvs accepted),TemporarySyntaxScopes.tables;
    exact(SourcePartialInvariant.tables C M H env0 model0 old).
Qed.
Lemma tableScopes0:BlockProjectionScopes.Scoped env0.
Proof. intros tbl ht;rewrite(SourcePartialInvariant.tables C M H env0 model0 old)in ht;contradiction. Qed.
Lemma growth:EnvironmentGrowth.Grows env0(em_cval model0)env1 cval1.
Proof. exact(ConstructedFormerStage.growth C M H env0 env1 model0 ops rawp p(B.blockRawRec rawp)cvs ctx holes indexRows data accepted context_run unique types). Qed.
Lemma whole1:SourceBasisFacts.Whole env1.
Proof.
  apply(TemporaryBasisFacts.whole ops env0 env1 rawp p(B.blockRawRec rawp)cvs accepted).
  exact(SourcePartialInvariant.whole C M H env0 model0 old).
Qed.
Lemma dependency1:SourceBasisFacts.Loaded env1 BasisQuot->SourceBasisFacts.Loaded env1 BasisEq.
Proof.
  apply(TemporaryBasisFacts.dependency ops env0 env1 rawp p(B.blockRawRec rawp)cvs accepted).
  exact(SourcePartialInvariant.dependency C M H env0 model0 old).
Qed.
Lemma agreement1:forall c ci,Env_find env1 c=Some ci->Env_find SourceBasisEnvironment.env c=Some ci->forall phi,
  cval1 c phi=em_cval(@SourceBasisEnvironment.model V C M H)c phi.
Proof.
  apply(TemporaryBasisFacts.agreement ops env0 env1 rawp p(B.blockRawRec rawp)cvs accepted(em_cval model0)cval1 growth).
  exact(SourcePartialInvariant.agreement C M H env0 model0 old).
Qed.
Lemma recursors1:BasisRecursorDispatch.Recursors env1.
Proof.
  apply(TemporaryBasisFacts.recursors ops env0 env1 rawp p(B.blockRawRec rawp)cvs accepted).
  exact(BasisRecursorDispatch.basis_backed env0 shape0).
Qed.
Lemma constructors1:TemporaryBasisFacts.ReservedConstructors env1.
Proof.
  apply(TemporaryBasisFacts.constructors ops env0 env1 rawp p(B.blockRawRec rawp)cvs accepted).
  exact(TemporaryBasisFacts.basis_constructors env0 shape0).
Qed.
Lemma structural1:NatEquationInvariant.Certified env1 cval1.
Proof.
  apply(NatEquationInvariant.conservative env0 model0 env1 model1 growth).
  - intros c hc hs;exact(TemporaryBasisFacts.native ops env0 env1 rawp p(B.blockRawRec rawp)cvs accepted c hs).
  - exact(SourcePartialInvariant.structural C M H env0 model0 old).
Qed.
Lemma wf1:NatWfInvariant.Certified env1 cval1.
Proof.
  apply(NatWfInvariant.conservative env0 model0 env1 model1 growth).
  - intros c hc hs;exact(TemporaryBasisFacts.native ops env0 env1 rawp p(B.blockRawRec rawp)cvs accepted c hs).
  - exact(SourcePartialInvariant.wf C M H env0 model0 old).
Qed.
Lemma units1:SourceUnitCertificate.UnitTypes env1 cval1.
Proof.
  exact(ConstructedUnitTypes.installed C M H env0 env1 model0 mode fuel sourceNp sourceDecl rawp p cvs ctx holes
    ctors outs dss sorts indexRows shape_run accepted context_run unique types groups_run alignment scopes0 rules0 rhs0 tableScopes0
    (UnitTypeInvariant.basis_backed env0(em_cval model0)shape0)).
Qed.
Definition env2:=B.consBlockCtors(ctxNumParams ctx)ctors env1.
Variable model2:EnvModel env2.
Hypothesis growth12:EnvironmentGrowth.Grows env1 cval1 env2(em_cval model2).
Hypothesis installed:forall m cs,nth_error ctors m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
  Env_find env2(cv_name cv)=Some(CICtor cv(ctxNumParams ctx)nf).
Lemma scopes2:SourceScopes.Scoped env2.
Proof.
  eapply ConstructorBasisFacts.scopes;[exact groups_run|].
  exact(TemporarySyntaxScopes.scopes ops env0 env1 rawp p(B.blockRawRec rawp)cvs accepted scopes0).
Qed.
Lemma tables2:env_tables env2=[].
Proof. unfold env2;rewrite B.consBlockCtors_tables;exact tables1. Qed.
Lemma whole2:SourceBasisFacts.Whole env2.
Proof. eapply ConstructorBasisFacts.whole;[exact groups_run|exact whole1]. Qed.
Lemma dependency2:SourceBasisFacts.Loaded env2 BasisQuot->SourceBasisFacts.Loaded env2 BasisEq.
Proof. eapply ConstructorBasisFacts.dependency;[exact groups_run|exact dependency1]. Qed.
Lemma agreement2:forall c ci,Env_find env2 c=Some ci->Env_find SourceBasisEnvironment.env c=Some ci->forall phi,
  em_cval model2 c phi=em_cval(@SourceBasisEnvironment.model V C M H)c phi.
Proof. eapply ConstructorBasisFacts.agreement;[exact groups_run|exact growth12|exact agreement1]. Qed.
Lemma recursors2:BasisRecursorDispatch.Recursors env2.
Proof. apply ConstructorBasisFacts.recursors;exact recursors1. Qed.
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
Lemma metadata2:SourceNullaryEta.Metadata env2.
Proof.
  eapply NullaryEtaMetadata.metadata with(ops:=ops)(env0:=env0)(sourceNp:=sourceNp)(sourceDecl:=sourceDecl)
    (rawp:=rawp)(p:=p)(isRec:=B.blockRawRec rawp)(cvs:=cvs)(holes:=holes)(sortss:=sorts);try eassumption.
  exact(SourceOrdinaryShape.inductives_reserved env0 shape0).
Qed.
Theorem sound:forall phi mode' fuel',verifiedChecks mode'=true->SourceKnot.Sound env2 model2 phi(pureKnot mode' fuel').
Proof.
  intros phi mode' fuel' hv;apply(@SourceStructureKnot.sound V ST(@from_core V C M H)env2 model2 phi).
  - exact scopes2.
  - exact structural2.
  - exact wf2.
  - exact(SourcePartialKnot.nat_capability env2 whole2).
  - intros d sn i e te te' T hr hi he;exfalso;exact(SourceBasisRestrictions.no_projection_inference env2 tables2 sn i e te' T hr).
  - intros d sn i e te te' T hr hi he;exfalso;exact(SourceBasisRestrictions.no_projection_inference env2 tables2 sn i e te' T hr).
  - intros k md hm lower;exact(BasisRecursorDispatch.reduction C M H env2 model2 recursors2 whole2 dependency2 agreement2 k md phi hm lower).
  - intros md r hm hs d sn i e e' hr;exfalso;exact(SourceBasisRestrictions.no_projection_reduction env2 tables2 md r d sn i e e' hr).
  - exact tables2.
  - exact metadata2.
  - exact units2.
  - exact hv.
Qed.
End Model.
End ConstructedConstructorKnot.
Print Assumptions ConstructedConstructorKnot.sound.
