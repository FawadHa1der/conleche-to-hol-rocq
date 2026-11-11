(** Actual full nested former and constructor installation over a signed
    source foundation. Both environment models and every semantic checker
    service are constructed from the prior state and executed checks.
    This stage precedes recursor/table installation and has no flat-kind,
    own-target, supplied carrier-law or supplied constructor-value premise. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity CoreKnot FormerCheckFacts AcceptedIndexBounds AcceptedMotiveRange
  HoleAcc EnvironmentGrowth SourceModelExtension SourceKnot SourceInstalledInvariant SourceInstalledResolution
  SourceFoundation SourceStoredFoundation SourceSignedFoundation SourceSignedContext SourceDataInvariant
  SourceResolveCapabilities SourceResolveNative SourceTablePresence CachedBlockStatic ConstructedFormerStage
  GeneralNestedTemporaryKnot NestedRootData NestedSemanticData NestedConstructorOutputs NestedConstructorBatch
  CurriedFormerInstall CurriedConstructorInstall.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralNestedConstructorStage.
Import BlockInstallation BlockPositivity CoreKnot.
Section Stage.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V))
  (OccChoice:P.Meta(V->@HoleAccessibility.Occ V)).
Variables(env0 env1:Env)(model0:EnvModel env0)(prior:SourceSignedFoundation.State C M H env0 model0)
  (mode:CheckMode)(fuel:nat)(np:nat)(decl:list ConstantInfo)(rawp p:InductiveBlocks.BlockShape)(cvs:list ConstantVal)
  (ctx:NestCtx)(holes:list Expr)(indexRows:list(list Level))(ctors:list(list(ConstantVal*nat)))
  (sorts:list(list(list Level)))(data:list(list NestedRootData.Datum)).
Local Abbreviation ops:=(opsAt mode fuel).
Local Abbreviation isRec:=(InductiveBlocks.blockRawRec rawp).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV)).
Local Abbreviation base:=(fun _:nat=>P.empty C M).
Local Abbreviation isorts:=(AcceptedIndexBounds.level ctx indexRows).
Local Abbreviation w phi:=(Level_eval phi(ctxSort ctx)).
Local Abbreviation u phi:=(fun q=>Level_eval phi(isorts q)).
Local Abbreviation pds:=(AcceptedMotiveRange.parameters cvs ctx).
Hypothesis shape_run:InductiveBlocks.blockShape np decl=Some rawp.
Hypothesis accepted:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis ctor_unique:Name_nodup(map(fun ca=>cv_name(fst ca))(concat ctors))=true.
Hypothesis verified:verifiedChecks mode=true.
Hypothesis groups_run:checkBlockCtors ops env1 env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret(ctors,sorts).
Hypothesis alignment:Forall2(Forall2(NestedRootData.Matches ops env1 ctx holes))ctors data.
Hypothesis uniform:nestUniform ctx ctors=ret tt.
Hypothesis abs_run:checkAbsCtorSortsAll ops env1 ctx ctors(map(map(NestedConstructorOutputs.output ctx))data)=ret tt.
Definition foundation0:=SourceStoredFoundation.foundation C M H env0 model0(SourceSignedFoundation.stored C M H env0 model0 prior).
Definition old:=SourceFoundation.semantic C M H env0 model0 foundation0.
Definition model1:=GeneralNestedTemporaryKnot.model1 C M H env0 env1 model0 mode fuel rawp p cvs ctx holes data indexRows
  accepted context_run unique old verified.
Local Abbreviation cval1:=(em_cval model1).
Lemma growth01:EnvironmentGrowth.Grows env0(em_cval model0)env1 cval1.
Proof. apply GeneralNestedTemporaryKnot.growth. Qed.
Definition foundation1:SourceSignedContext.Holds C M H env1 cval1 ctx:=
  SourceSignedContext.former C M H env0 model0 prior ops rawp isRec env1 cvs p ctx holes cval1
    accepted context_run(SourceModelExtension.grows _ _ _ _ growth01).
Definition calls0 phi:=SourceInstalledInvariant.core C M H env0 model0 old phi fuel mode verified.
Definition calls1 phi f:SourceKnot.Sound env1 model1 phi(pureKnot mode f):=
  GeneralNestedTemporaryKnot.sound C M H env0 env1 model0 mode fuel np decl rawp p cvs ctx holes ctors data sorts indexRows
    shape_run accepted context_run unique old verified groups_run alignment phi mode f verified.
Lemma index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Proof. intros m cv found;cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV found);reflexivity. Qed.
Lemma static0:CachedBlockStatic.Holds env0.
Proof.
  constructor;[exact(SourceInstalledInvariant.scoped C M H env0 model0 old)|exact(SourceInstalledInvariant.rules C M H env0 model0 old)|
    exact(SourceInstalledInvariant.rhs C M H env0 model0 old)|exact(SourceInstalledInvariant.table_scope C M H env0 model0 old)].
Qed.
Lemma native0:SourceResolveNative.Installed env0.
Proof. exact(SourceResolveCapabilities.certified env0 model0(SourceInstalledInvariant.structural C M H env0 model0 old)(SourceInstalledInvariant.wf C M H env0 model0 old)). Qed.
Lemma assignments:forall m name,nth_error(ctxNames ctx)m=Some name->forall phi,
  cval1 name phi=CurriedFormerInstallation.curried C M H(em_cval model0)env0 phi ctx(w phi)(u phi)ids(NestedSemanticData.table data)base(pds m)m.
Proof. apply ConstructedFormerStage.assignments. Qed.
Local Opaque model1.
Definition env2:=InductiveBlocks.consBlockCtors(ctxNumParams ctx)ctors env1.
Definition stage12:
  {out:EnvModel env2 & EnvironmentGrowth.Grows env1 cval1 env2(em_cval out)/\
    forall m cs,nth_error ctors m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
      Env_find env2(cv_name cv)=Some(CICtor cv(ctxNumParams ctx)nf)/\forall phi,
      em_cval out(cv_name cv)phi=CurriedConstructorInstallation.curried C M H cval1 env1 phi ctx(w phi)(u phi)ids
        (NestedSemanticData.table data)base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)m j}.
Proof.
  eapply NestedConstructorBatch.installed with(model0:=model0)(mode:=mode)(fuel:=fuel)(np:=np)(decl:=decl)(rawp:=rawp)(p:=p)
    (isRec:=isRec)(cvs:=cvs)(holes:=holes)(indexRows:=indexRows)(sorts:=sorts);try eassumption.
  all:first[exact index_fields|exact growth01|exact(SourceFoundation.resolution C M H env0 model0 foundation0)|
    exact(SourceDataInvariant.table_presence _ _(SourceInstalledInvariant.data C M H env0 model0 old))|
    exact native0|exact static0|exact foundation1|exact calls0|exact calls1|exact assignments].
Defined.
Definition model2:EnvModel env2:=projT1 stage12.
Theorem growth12:EnvironmentGrowth.Grows env1 cval1 env2(em_cval model2).
Proof. exact(proj1(projT2 stage12)). Qed.
Theorem growth:EnvironmentGrowth.Grows env0(em_cval model0)env2(em_cval model2).
Proof. exact(EnvironmentGrowth.grows_trans growth01 growth12). Qed.
Theorem constructors:forall m cs,nth_error ctors m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
  Env_find env2(cv_name cv)=Some(CICtor cv(ctxNumParams ctx)nf)/\forall phi,
  em_cval model2(cv_name cv)phi=CurriedConstructorInstallation.curried C M H cval1 env1 phi ctx(w phi)(u phi)ids
    (NestedSemanticData.table data)base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)m j.
Proof. exact(proj2(projT2 stage12)). Qed.
Definition installed:EnvironmentGrowth.GrowingModel model0 env2.
Proof. exists model2;exact growth. Defined.
End Stage.
End GeneralNestedConstructorStage.
Print Assumptions GeneralNestedConstructorStage.installed.
