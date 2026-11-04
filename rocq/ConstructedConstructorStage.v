(** Join actual former construction with the accepted constructor installer.
    Neither the temporary former model nor its assignment equations are
    supplied by the caller. Correctness of source services in that concrete
    temporary model remains an explicit interface to the checker invariant. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenTyping FlatPosMono HoleMono HoleFrame HoleAcc FlatTeleAcc FlatBlockAccess CtorDataExtraction CtorReturn
  FormerCheckFacts FormerLookupFacts ConstructorGroupFacts ConstructorBatchFacts ConstructorBatchInstall
  CurriedFormerInstall CurriedConstructorInstall FormerReplacementReading ReadFormerApplications AcceptedMotiveRange
  ReadNameSupport DeclaredValueLevels EnvironmentGrowth SourceClaims ConstructorStageConditions AcceptedBlockMetadata AcceptedDeclaredSupport AcceptedIndexBounds AcceptedReadSupport FlatNameSupport ConstructedFormerStage SupportedConstructorBatch.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructedConstructorStage.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Stage.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1:Env)(model0:EnvModel env0)(ops:CheckerOps)
  (rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr)
  (indexRows:list(list Level))(ctors:list(list(ConstantVal*nat)))(outs:list(list(list NestFieldKind*Expr)))
  (dss:list(list FlatBlockAccessibility.CtorDatum))(checkedSorts:list(list(list Level)))(sourceNp:nat)(sourceDecl:list ConstantInfo).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV)).
Local Abbreviation isorts:=(AcceptedIndexBounds.level ctx indexRows).
Local Abbreviation sortss:=(fun m=>nth m checkedSorts []).
Local Abbreviation prop:=(InductiveBlocks.bs_isProp p).
Local Abbreviation large:=(InductiveBlocks.bs_large p).
Local Abbreviation cval0:=(em_cval model0).
Local Abbreviation data:=(fun m=>nth m dss []).
Local Abbreviation base:=(fun _:nat=>P.empty C M).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation w phi:=(Level_eval phi(ctxSort ctx)).
Local Abbreviation u phi:=(fun m=>Level_eval phi(isorts m)).
Local Abbreviation pds:=(AcceptedMotiveRange.parameters cvs ctx).
Hypothesis shape_run:InductiveBlocks.blockShape sourceNp sourceDecl=Some rawp.
Hypothesis block_run:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis names_unique:NoDup(ctxNames ctx).
Hypothesis ctor_unique:Name_nodup(map(fun ca=>cv_name(fst ca))(concat ctors))=true.
Hypothesis defeq:forall phi d a b,opDefEq ops env0 d a b=ret true->SourceClaims.DefEq env0 model0 phi d a b.
Hypothesis types:forall phi cv,checkConstantVal ops env0 cv=ret tt->forall rho,
  WellDenoted cval0 env0 phi rho(cv_type cv) /\IsTy(interp cval0 env0 phi rho(cv_type cv)).
Definition model1:EnvModel env1:=ConstructedFormerStage.model C M H env0 env1 model0 ops rawp p isRec cvs ctx holes indexRows data
  block_run context_run names_unique(fun cv hc phi rho=>types phi cv hc rho).
Local Abbreviation cval1:=(em_cval model1).
Lemma growth01:EnvironmentGrowth.Grows env0 cval0 env1 cval1.
Proof. apply ConstructedFormerStage.growth. Qed.
Lemma index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Proof. intros m cv hc;cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV hc);reflexivity. Qed.
Hypothesis defeq_current:forall phi d a b,opDefEq ops env1 d a b=ret true->SourceClaims.DefEq env1 model1 phi d a b.
Hypothesis types_current:forall phi cv,checkConstantVal ops env1 cv=ret tt->forall rho,
  WellDenoted cval1 env1 phi rho(cv_type cv) /\IsTy(interp cval1 env1 phi rho(cv_type cv)).
Hypothesis infer_current:forall phi d e ty,opInfer ops env1 d e=ret ty->SourceClaims.Full env1 model1 phi d e ty.
Hypothesis sort_current:forall phi d ty s,opEnsureSort ops env1 d ty=ret s->SourceClaims.Red env1 model1 phi d ty(ESort s).
Hypothesis whnf:forall phi,WhnfTypeReading cval1 env1 phi ops.
Hypothesis whnf_current:forall phi dep e nf,opWhnf ops env1 dep e=ret nf->SourceClaims.Red env1 model1 phi dep e nf.
Hypothesis alignment:ConstructorDataExtraction.ListTriple
  (ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env1 ctx holes))ctors outs dss.
Hypothesis groups_run:checkBlockCtors ops env1 env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret(ctors,checkedSorts).
Hypothesis abs_run:checkAbsCtorSortsAll ops env1 ctx ctors outs=ret tt.
Hypothesis old_types:forall name ci,Env_find env0 name=Some ci->constsResolve env0(cv_type(toConstantVal ci))=true.
Hypothesis whnf_support:forall dep e nf,opWhnf ops env1 dep e=ret nf->constsResolve env1 e=true->constsResolve env1 nf=true.
Hypothesis literal_support:forall m d,In d(data m)->forall e,
  In e(FlatBlockAccessibility.normalFields ctx d++FlatBlockAccessibility.resultIndices ctx d)->FlatNameSupport.literals env0 e=true.
Lemma assignments:forall m name,nth_error(ctxNames ctx)m=Some name->forall phi,
  cval1 name phi=CurriedFormerInstallation.curried C M H cval0 env0 phi ctx(w phi)(u phi)ids data base(pds m)m.
Proof. apply ConstructedFormerStage.assignments. Qed.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)
  (TreeMeta:P.Meta(Accessibility.BT V)).
Definition env2:=InductiveBlocks.consBlockCtors(ctxNumParams ctx)ctors env1.
Definition stage12:
  {out:EnvModel env2 & EnvironmentGrowth.Grows env1 cval1 env2(em_cval out) /\
    forall m cs,nth_error ctors m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
      Env_find env2(cv_name cv)=Some(CICtor cv(ctxNumParams ctx)nf) /\forall phi,
      em_cval out(cv_name cv)phi=CurriedConstructorInstallation.curried C M H cval1 env1 phi ctx(w phi)(u phi)ids data base
        (FormerCheckFacts.parameters(ctxNumParams ctx)cv)m j}.
Proof.
  eapply SupportedConstructorBatch.installed with(model0:=model0)(ops:=ops)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)(holes:=holes)
    (outs:=outs)(checkedSorts:=checkedSorts)(sourceNp:=sourceNp)(sourceDecl:=sourceDecl);try eassumption.
  - exact growth01.
  - exact index_fields.
  - exact assignments.
Defined.
Definition model2:EnvModel env2:=projT1 stage12.
Theorem growth12:EnvironmentGrowth.Grows env1 cval1 env2(em_cval model2).
Proof. exact(proj1(projT2 stage12)). Qed.
Theorem growth:EnvironmentGrowth.Grows env0 cval0 env2(em_cval model2).
Proof. exact(EnvironmentGrowth.grows_trans growth01 growth12). Qed.
Theorem constructors:forall m cs,nth_error ctors m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
  Env_find env2(cv_name cv)=Some(CICtor cv(ctxNumParams ctx)nf) /\forall phi,
  em_cval model2(cv_name cv)phi=CurriedConstructorInstallation.curried C M H cval1 env1 phi ctx(w phi)(u phi)ids data base
    (FormerCheckFacts.parameters(ctxNumParams ctx)cv)m j.
Proof. exact(proj2(projT2 stage12)). Qed.
Definition installed:EnvironmentGrowth.GrowingModel model0 env2.
Proof. exists model2;exact growth. Defined.
End Stage.
End ConstructedConstructorStage.
Print Assumptions ConstructedConstructorStage.installed.
