(** Construct the actual former and constructor environment from a
    general installed source model. All semantic checker services in the
    temporary former environment are proved by the actual six-slot knot.
    Literal and normalized name support are derived from actual checks.
    Old raw stored syntax and foundation metatheory remain explicit; this
    stage precedes general recursor and projection-table installation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive.
From ConLeche Require Import SetTheory.
From ConLeche Require Import CoreBridge.
From ConLeche Require Import Access.
From ConLeche Require Import Syntax.
From ConLeche Require Import Denotes.
From ConLeche Require Import Semantics.
From ConLeche Require Import BlockParts.
From ConLeche Require Import BlockInstall.
From ConLeche Require Import BlockPositivity.
From ConLeche Require Import OpenTyping.
From ConLeche Require Import FlatPosMono.
From ConLeche Require Import HoleMono.
From ConLeche Require Import HoleFrame.
From ConLeche Require Import HoleAcc.
From ConLeche Require Import FlatTeleAcc.
From ConLeche Require Import FlatBlockAccess.
From ConLeche Require Import CtorDataExtraction.
From ConLeche Require Import CtorReturn.
From ConLeche Require Import FormerCheckFacts.
From ConLeche Require Import FormerLookupFacts.
From ConLeche Require Import ConstructorGroupFacts.
From ConLeche Require Import ConstructorBatchFacts.
From ConLeche Require Import ConstructorBatchInstall.
From ConLeche Require Import CurriedFormerInstall.
From ConLeche Require Import CurriedConstructorInstall.
From ConLeche Require Import FormerReplacementReading.
From ConLeche Require Import ReadFormerApplications.
From ConLeche Require Import AcceptedMotiveRange.
From ConLeche Require Import ReadNameSupport.
From ConLeche Require Import DeclaredValueLevels.
From ConLeche Require Import EnvironmentGrowth.
From ConLeche Require Import SourceClaims.
From ConLeche Require Import ConstructorStageConditions.
From ConLeche Require Import AcceptedBlockMetadata.
From ConLeche Require Import AcceptedDeclaredSupport.
From ConLeche Require Import AcceptedIndexBounds.
From ConLeche Require Import AcceptedReadSupport.
From ConLeche Require Import FlatNameSupport.
From ConLeche Require Import ConstructedFormerStage.
From ConLeche Require Import SourceSupportedConstructorBatch.
From ConLeche Require Import SourceServices.
From ConLeche Require Import SourceKnot.
From ConLeche Require Import CoreKnot.
From ConLeche Require Import CoreReduction.
From ConLeche Require Import SourceTemporaryResolve.
From ConLeche Require Import SourceResolveStored.
From ConLeche Require Import SourceResolveCapabilities.
From ConLeche Require Import SourceResolveNative.
From ConLeche Require Import NatEquationInvariant.
From ConLeche Require Import NatWfInvariant.
From ConLeche Require Import TemporaryBasisFacts.
From ConLeche Require Import TemporarySyntaxScopes.
From ConLeche Require Import SourceLiteralInputs.
From ConLeche Require Import SourceDatumLiterals.
From ConLeche Require Import FormerLiteralSupport.
From ConLeche Require Import SourceFrame.
From ConLeche Require Import RecordedConstructorChecks.
From ConLeche Require Import AbsoluteFieldChecks.
From ConLeche Require Import GeneralTemporaryKnot.
From ConLeche Require Import GeneralTemporaryResolution.
From ConLeche Require Import SourceInstalledInvariant.
From ConLeche Require Import SourceDataInvariant.
From ConLeche Require Import SourceResolveMajor.
From ConLeche Require Import SourceResolveSyntax.

Import ListNotations.
Unset Implicit Arguments.
Module GeneralConstructorStage.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Stage.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1:Env)(model0:EnvModel env0)(mode:CheckMode)(fuel:nat)
  (rawp p:InductiveBlocks.BlockShape)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr)
  (indexRows:list(list Level))(ctors:list(list(ConstantVal*nat)))(outs:list(list(list NestFieldKind*Expr)))
  (dss:list(list FlatBlockAccessibility.CtorDatum))(checkedSorts:list(list(list Level)))(sourceNp:nat)(sourceDecl:list ConstantInfo).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Local Abbreviation isRec:=(InductiveBlocks.blockRawRec rawp).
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
Hypothesis old:SourceInstalledInvariant.Holds C M H env0 model0.
Hypothesis verified:verifiedChecks mode=true.
Definition calls0 phi:=SourceInstalledInvariant.core C M H env0 model0 old phi fuel mode verified.
Definition types phi cv hc rho:=SourceServices.checked_type env0 model0(CoreKnot.pureKnot mode fuel)calls0 cv hc phi rho.
Definition defeq:=SourceServices.defeq env0 model0(CoreKnot.pureKnot mode fuel)calls0.
Definition model1:EnvModel env1:=GeneralTemporaryKnot.model1 C M H env0 env1 model0 mode fuel rawp p cvs ctx holes dss indexRows
  block_run context_run names_unique old verified.
Local Abbreviation cval1:=(em_cval model1).
Lemma growth01:EnvironmentGrowth.Grows env0 cval0 env1 cval1.
Proof. apply ConstructedFormerStage.growth. Qed.
Lemma index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Proof. intros m cv hc;cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV hc);reflexivity. Qed.
Hypothesis alignment:ConstructorDataExtraction.ListTriple
  (ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env1 ctx holes))ctors outs dss.
Hypothesis groups_run:checkBlockCtors ops env1 env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret(ctors,checkedSorts).
Definition calls1 phi:SourceKnot.Sound env1 model1 phi(CoreKnot.pureKnot mode fuel).
Proof.
  exact(GeneralTemporaryKnot.sound C M H env0 env1 model0 mode fuel sourceNp sourceDecl rawp p cvs ctx holes
    ctors outs dss checkedSorts indexRows shape_run block_run context_run names_unique old verified groups_run alignment phi mode fuel verified).
Defined.
Definition defeq_current:=SourceServices.defeq env1 model1(CoreKnot.pureKnot mode fuel)calls1.
Definition types_current phi cv hc rho:=SourceServices.checked_type env1 model1(CoreKnot.pureKnot mode fuel)calls1 cv hc phi rho.
Definition infer_current:=SourceServices.infer env1 model1(CoreKnot.pureKnot mode fuel)calls1.
Definition sort_current:=SourceServices.sort env1 model1(CoreKnot.pureKnot mode fuel)calls1.
Definition whnf_current phi:=SourceKnot.whnf_sound env1 model1 phi(CoreKnot.pureKnot mode fuel)(calls1 phi).
Hypothesis abs_run:checkAbsCtorSortsAll ops env1 ctx ctors outs=ret tt.
Hypothesis old_stored:SourceResolveStored.Stored env0.
Definition old_types:=SourceResolveStored.types env0 old_stored.
Lemma stored1:SourceResolveStored.Stored env1.
Proof. exact(SourceTemporaryResolve.stored ops env0 env1 rawp p isRec cvs block_run old_stored). Qed.
Hypothesis old_heads:SourceResolveMajor.Installed env0.
Hypothesis old_projections:SourceResolveSyntax.Projections env0.
Lemma native1:SourceResolveNative.Installed env1.
Proof.
  apply(SourceResolveCapabilities.certified env1 model1).
  - apply(NatEquationInvariant.conservative env0 model0 env1 model1 growth01).
    + intros c hc hs;exact(TemporaryBasisFacts.native ops env0 env1 rawp p isRec cvs block_run c hs).
    + exact(SourceInstalledInvariant.structural C M H env0 model0 old).
  - apply(NatWfInvariant.conservative env0 model0 env1 model1 growth01).
    + intros c hc hs;exact(TemporaryBasisFacts.native ops env0 env1 rawp p isRec cvs block_run c hs).
    + exact(SourceInstalledInvariant.wf C M H env0 model0 old).
Qed.
Lemma whnf_support:forall dep e nf,opWhnf ops env1 dep e=ret nf->constsResolve env1 e=true->constsResolve env1 nf=true.
Proof.
  exact(GeneralTemporaryResolution.whnf ops env0 env1 cval0 cval1 rawp p isRec cvs block_run growth01 old_stored
    old_heads old_projections(SourceDataInvariant.table_presence _ _ (SourceInstalledInvariant.data C M H env0 model0 old))native1 fuel mode).
Qed.
Lemma raw_framed:forall m d,In d(data m)->SourceFrame.Frame(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Proof.
  intros m d hd;eapply SourceSupportedConstructorBatch.raw_framed with(env0:=env0)(model0:=model0)(model1:=model1)(ids:=ids)(dss:=dss)(rawp:=rawp)(p:=p)
    (isRec:=isRec)(cvs:=cvs)(holes:=holes)(ctors:=ctors)(outs:=outs)(checkedSorts:=checkedSorts)(sourceNp:=sourceNp)(sourceDecl:=sourceDecl);
    try eassumption.
  all:first[exact growth01|exact types|exact index_fields|exact infer_current|exact sort_current].
Qed.
Lemma literal_inputs:forall dep e ty,opInfer ops env1 dep e=ret ty->SourceLiteralInputs.guarded env1 e=true.
Proof. exact(SourceLiteralInputs.full fuel mode env1). Qed.
Lemma normal_frames:forall dep e nf,opWhnf ops env1 dep e=ret nf->SourceFrame.Frame dep e->
  SourceFrame.Frame dep nf /\SourceFrame.LeavesSub nf e.
Proof. intros dep e nf hr hf;destruct(whnf_current(fun _=>0)dep e nf hr hf)as[hn[hl _]];auto. Qed.
Lemma literal_support:forall m d,In d(data m)->forall e,
  In e(FlatBlockAccessibility.normalFields ctx d++FlatBlockAccessibility.resultIndices ctx d)->FlatNameSupport.literals env0 e=true.
Proof.
  intros m d hd e he;destruct(RecordedConstructorChecks.datum _ _ _ _ _ _ _ alignment m d hd)
    as[cs[os[j[cv[nf[out[hc[ho[hj[hout hdata]]]]]]]]]].
  apply(SourceLiteralInputs.old_literals e env0 env1).
  - exact(FormerLiteralSupport.nat_guard_old ops env0 env1 rawp p isRec cvs ctx holes block_run context_run names_unique old_types).
  - exact(FormerLiteralSupport.str_guard_old ops env0 env1 rawp p isRec cvs ctx holes block_run context_run names_unique old_types).
  - exact(SourceDatumLiterals.datum ops env1 literal_inputs normal_frames ctx holes cs os j cv nf out d hdata(raw_framed m d hd)
      (AbsoluteFieldChecks.group _ _ _ _ _ abs_run m cs os hc ho)hj hout e he).
Qed.
Lemma assignments:forall m name,nth_error(ctxNames ctx)m=Some name->forall phi,
  cval1 name phi=CurriedFormerInstallation.curried C M H cval0 env0 phi ctx(w phi)(u phi)ids data base(pds m)m.
Proof. apply ConstructedFormerStage.assignments. Qed.
(** Keep the constructed model and source recursion opaque during higher-level
    interface matching. Their equations were established above. *)
Local Opaque model1 CoreKnot.pureKnot.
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
  eapply SourceSupportedConstructorBatch.installed with(env0:=env0)(env1:=env1)(model0:=model0)(model1:=model1)(indexRows:=indexRows)(ids:=ids)(dss:=dss)(ops:=ops)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)(holes:=holes)
    (outs:=outs)(checkedSorts:=checkedSorts)(sourceNp:=sourceNp)(sourceDecl:=sourceDecl);try eassumption.
  all:first[exact growth01|exact defeq|exact types|exact index_fields|exact defeq_current|exact types_current|
    exact infer_current|exact sort_current|exact whnf_current|exact old_types|exact whnf_support|exact literal_support|exact assignments].
Defined.
Local Transparent model1 CoreKnot.pureKnot.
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
End GeneralConstructorStage.
Print Assumptions GeneralConstructorStage.installed.
