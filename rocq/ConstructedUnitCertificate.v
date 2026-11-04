(** The actual unitlike certificate over the newly constructed temporary
    former model. Every new-member semantic contract is derived from the
    accepted block. The recursive semantic premise ranges only over the
    actual lower pure knot; its Pi rigidity is proved by CoreRigid. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockParts BlockInstall BlockPositivity CoreKnot CtorDataExtraction FlatBlockAccess FormerCheckFacts FormerLookupFacts
  AcceptedBlockMetadata AcceptedIndexBounds AcceptedMotiveRange ConstructedFormerStage CurriedFormerInstall
  SourceScopes SourceProjectionFrames CachedStoredFrames CachedIotaFrames SourceUnitlikeFormer UnitlikeIndexShape NamedUnitlikeFormer SourceUnitCertificate BlockHoleFacts EnvironmentGrowth TemporarySyntaxScopes BlockProjectionScopes ConstructedUnitTypes SourceKnot SourceClaims CoreCertificates CoreReduction.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructedUnitCertificate.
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
Hypothesis types:forall cv,checkConstantVal ops env0 cv=ret tt->forall phi rho,
  WellDenoted(em_cval model0)env0 phi rho(cv_type cv) /\IsTy(interp(em_cval model0)env0 phi rho(cv_type cv)).
Definition model1:EnvModel env1:=ConstructedFormerStage.model C M H env0 env1 model0 ops rawp p(B.blockRawRec rawp)cvs ctx holes
  indexRows data accepted context_run unique types.
Local Abbreviation cval1:=(em_cval model1).
Hypothesis groups_run:checkBlockCtors ops env1 env1 p(combine(B.bs_members p)cvs)=ret(ctors,sorts).
Hypothesis alignment:ConstructorDataExtraction.ListTriple
  (ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env1 ctx holes))ctors outs dss.
Hypothesis scopes0:SourceScopes.Scoped env0.
Hypothesis rules0:CachedStoredFrames.RulesScope env0.
Hypothesis rhs0:CachedIotaFrames.RhsScope env0.
Hypothesis projections0:BlockProjectionScopes.Scoped env0.
Let scopes:=TemporarySyntaxScopes.scopes ops env0 env1 rawp p(B.blockRawRec rawp)cvs accepted scopes0.
Let rules:=TemporarySyntaxScopes.rules ops env0 env1 rawp p(B.blockRawRec rawp)cvs accepted rules0.
Let rhs:=TemporarySyntaxScopes.rhs ops env0 env1 rawp p(B.blockRawRec rawp)cvs accepted rhs0.
Let projections:=TemporarySyntaxScopes.projections ops env0 env1 rawp p(B.blockRawRec rawp)cvs accepted projections0.
Hypothesis old_units:SourceUnitCertificate.UnitTypes env0(em_cval model0).
Theorem sound:forall phi mode' fuel',SourceKnot.Sound env1 model1 phi(pureKnot mode' fuel')->forall d a b,
  CoreCertificates.structUnitCert(pureKnot mode' fuel')env1 d a b=ret true->SourceClaims.DefEq env1 model1 phi d a b.
Proof.
  intros phi mode' fuel' hs;apply(SourceUnitCertificate.sound env1 model1 phi mode' fuel').
  - exact(SourceKnot.io_sound env1 model1 phi _ hs).
  - exact(SourceKnot.whnf_sound env1 model1 phi _ hs).
  - exact(SourceKnot.defeq_sound env1 model1 phi _ hs).
  - exact(ConstructedUnitTypes.installed C M H env0 env1 model0 mode fuel sourceNp sourceDecl rawp p cvs ctx holes
      ctors outs dss sorts indexRows shape_run accepted context_run unique types groups_run alignment scopes0 rules0 rhs0 projections0 old_units).
Qed.
End Model.
End ConstructedUnitCertificate.
Print Assumptions ConstructedUnitCertificate.sound.
