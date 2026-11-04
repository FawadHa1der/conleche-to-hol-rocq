(** Install all actual checked constructors using the constructed
    former assignment. Scope, grading, field sizing, parameter agreement
    and former applications are derived from source runs. The recognized raw block also supplies all metadata, arities and
    declared universe support. Lookup support is derived from the accepted runs, raw normalization support
    and the old literal signatures. The former assignment, source services
    and explicit foundation metatheory remain visible. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenTyping FlatPosMono HoleMono HoleFrame HoleAcc FlatTeleAcc FlatBlockAccess CtorDataExtraction CtorReturn
  FormerCheckFacts FormerLookupFacts ConstructorGroupFacts ConstructorBatchFacts ConstructorBatchInstall
  CurriedFormerInstall CurriedConstructorInstall FormerReplacementReading ReadFormerApplications AcceptedMotiveRange
  ReadNameSupport DeclaredValueLevels EnvironmentGrowth SourceClaims ConstructorStageConditions AcceptedBlockMetadata AcceptedDeclaredSupport AcceptedIndexBounds AcceptedReadSupport FlatNameSupport SourceDeclaredSupport SourceRetainedTyping SourceConstructorBatch SourceConstructorAnnotations SourceConstructorSizing SourceFramedReading
  BlockRecursor SourceFrame SourceVariableBindings ParameterContextBridge AcceptedCrestContext RecordedConstructorChecks.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSupportedConstructorBatch.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1:Env)(model0:EnvModel env0)(model1:EnvModel env1)(ops:CheckerOps)
  (rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr)
  (indexRows:list(list Level))(ids:nat->list Expr)(ctors:list(list(ConstantVal*nat)))(outs:list(list(list NestFieldKind*Expr)))
  (dss:list(list FlatBlockAccessibility.CtorDatum))(checkedSorts:list(list(list Level)))(sourceNp:nat)(sourceDecl:list ConstantInfo).
Local Abbreviation isorts:=(AcceptedIndexBounds.level ctx indexRows).
Local Abbreviation sortss:=(fun m=>nth m checkedSorts []).
Local Abbreviation prop:=(InductiveBlocks.bs_isProp p).
Local Abbreviation large:=(InductiveBlocks.bs_large p).
Local Abbreviation cval0:=(em_cval model0).
Local Abbreviation cval1:=(em_cval model1).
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
Hypothesis growth:EnvironmentGrowth.Grows env0 cval0 env1 cval1.
Hypothesis defeq:forall phi d a b,opDefEq ops env0 d a b=ret true->SourceClaims.DefEq env0 model0 phi d a b.
Hypothesis types:forall phi cv,checkConstantVal ops env0 cv=ret tt->forall rho,
  WellDenoted cval0 env0 phi rho(cv_type cv) /\IsTy(interp cval0 env0 phi rho(cv_type cv)).
Hypothesis index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Hypothesis defeq_current:forall phi d a b,opDefEq ops env1 d a b=ret true->SourceClaims.DefEq env1 model1 phi d a b.
Hypothesis types_current:forall phi cv,checkConstantVal ops env1 cv=ret tt->forall rho,
  WellDenoted cval1 env1 phi rho(cv_type cv) /\IsTy(interp cval1 env1 phi rho(cv_type cv)).
Hypothesis infer_current:forall phi d e ty,opInfer ops env1 d e=ret ty->SourceClaims.Full env1 model1 phi d e ty.
Hypothesis sort_current:forall phi d ty s,opEnsureSort ops env1 d ty=ret s->SourceClaims.Red env1 model1 phi d ty(ESort s).
Hypothesis whnf_current:forall phi dep e nf,opWhnf ops env1 dep e=ret nf->SourceClaims.Red env1 model1 phi dep e nf.
Hypothesis alignment:ConstructorDataExtraction.ListTriple
  (ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env1 ctx holes))ctors outs dss.
Hypothesis groups_run:checkBlockCtors ops env1 env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret(ctors,checkedSorts).
Hypothesis abs_run:checkAbsCtorSortsAll ops env1 ctx ctors outs=ret tt.
Hypothesis old_types:forall name ci,Env_find env0 name=Some ci->constsResolve env0(cv_type(toConstantVal ci))=true.
Hypothesis whnf_support:forall dep e nf,opWhnf ops env1 dep e=ret nf->constsResolve env1 e=true->constsResolve env1 nf=true.
Hypothesis literal_support:forall m d,In d(data m)->forall e,
  In e(FlatBlockAccessibility.normalFields ctx d++FlatBlockAccessibility.resultIndices ctx d)->FlatNameSupport.literals env0 e=true.
Hypothesis assignments:forall m name,nth_error(ctxNames ctx)m=Some name->forall phi,
  cval1 name phi=CurriedFormerInstallation.curried C M H cval0 env0 phi ctx(w phi)(u phi)ids data base(pds m)m.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)
  (TreeMeta:P.Meta(Accessibility.BT V)).
Lemma names:map cv_name cvs=ctxNames ctx.
Proof. exact(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ block_run context_run). Qed.
Lemma resolved:forall m,m<k->ReadNameSupport.Support env0 ctx ids data(pds m).
Proof.
  intros m hm;unfold AcceptedMotiveRange.parameters.
  eapply AcceptedReadSupport.support with(ops:=ops)(env1:=env1)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)(holes:=holes)
    (ctors:=ctors)(outs:=outs)(checkedSorts:=checkedSorts);try eassumption.
  apply nth_error_nth';rewrite <-names,length_map in hm;exact hm.
Qed.
Lemma levels:forall cv nf,In(cv,nf)(concat ctors)->cv_lparams cv=ctxLps ctx.
Proof. exact(AcceptedBlockMetadata.constructor_levels _ _ _ _ _ _ _ _ _ _ _ shape_run block_run context_run _ _ groups_run). Qed.
Lemma metadata:forall m name,nth_error(ctxNames ctx)m=Some name->exists ci,
  Env_find env1 name=Some ci /\cv_lparams(toConstantVal ci)=ctxLps ctx.
Proof. exact(AcceptedBlockMetadata.metadata _ _ _ _ _ _ _ _ _ _ _ shape_run block_run context_run names_unique). Qed.
Lemma arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Proof. eapply AcceptedBlockMetadata.arity with(ops:=ops)(env0:=env0)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)(holes:=holes);eassumption. Qed.
Lemma ctor_runs:forall m cs,nth_error ctors m=Some cs->
  checkSumCtors ops env1 env1(nth m(ctxNames ctx)NAnon)(ctxLps ctx)(ctxNumParams ctx)(length(ids m))(ctxSort ctx)prop large
    (nth m cvs InductiveBlocks.defaultCV)cs=ret(cs,sortss m).
Proof. eapply AcceptedBlockMetadata.constructor_runs with(ops:=ops)(env0:=env0)(rawp:=rawp)(isRec:=isRec)(cvs:=cvs)(holes:=holes);eassumption. Qed.
Lemma sort_declared:Level_allParamsDefined(ctxLps ctx)(ctxSort ctx)=true.
Proof. exact(AcceptedDeclaredSupport.sort_defined _ _ _ _ _ _ _ _ _ _ _ shape_run block_run context_run). Qed.
Lemma indices_declared:forall m,m<k->Level_allParamsDefined(ctxLps ctx)(isorts m)=true.
Proof. intros;apply AcceptedIndexBounds.level_defined. Qed.
Lemma raw_framed:forall m d,In d(data m)->SourceFrame.Frame(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Proof.
  intros m d hd;destruct(RecordedConstructorChecks.datum _ _ _ _ _ _ _ alignment m d hd)
    as[cs[os[j[cv[nf[out[hc[ho[hj[hout hdata]]]]]]]]]].
  destruct(ConstructorStageConditions.checked env1 ops cvs ctx ids ctors sortss prop large ctor_runs levels m cs j cv nf hc hj)as[hcheck hl].
  assert(hframed:ParameterContextBridge.FramedType cval1 env1(fun _=>0)
    (SourceVariableBindings.ContextOf(ctxParams ctx++holes))(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)).
  { eapply AcceptedCrestContext.framed with(env0:=env0)(model0:=model0)(rawp:=rawp)(isRec:=isRec)(ids:=ids)(ctor:=cv)(nf:=nf)(recorded:=out)
      (g:=BlockRecursors.mkClassGen(ctxNumParams ctx)[][][][][]LZero[]);try eassumption;try reflexivity.
    - exact(types(fun _=>0)).
    - exact(infer_current(fun _=>0)).
    - exact(sort_current(fun _=>0)). }
  exact(proj1 hframed).
Qed.
Lemma declared:forall m,m<k->DeclaredValueLevels.Support(ctxLps ctx)ctx ids data(pds m).
Proof.
  intros m hm;apply(SourceDeclaredSupport.support env1 ops ctx holes ctors outs dss
    alignment(SourceRetainedTyping.normal_frame C M H env1 model1(fun _=>0)ops(whnf_current(fun _=>0)))raw_framed abs_run ids(pds m)).
  - unfold AcceptedMotiveRange.parameters;apply(proj1(AcceptedDeclaredSupport.former _ _ _ _ _ _ _ _ _ _ _ ids
      shape_run block_run context_run index_fields m _ ltac:(apply nth_error_nth';rewrite <-names,length_map in hm;exact hm))).
  - intros j hj;apply(proj2(AcceptedDeclaredSupport.former _ _ _ _ _ _ _ _ _ _ _ ids
      shape_run block_run context_run index_fields j(nth j cvs InductiveBlocks.defaultCV)ltac:(apply nth_error_nth';rewrite <-names,length_map in hj;exact hj))).
Qed.
Lemma parameters:forall phi ctor nf,In(ctor,nf)(concat ctors)->forall values,
  HoleMonotonicity.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)ctor)values->
  forall m,m<k->HoleMonotonicity.SpineFit cval1 env1 phi base(pds m)values.
Proof.
  pose proof ctor_runs as hruns;intros phi ctor nf hc values hv m hm;unfold AcceptedMotiveRange.parameters.
  eapply ConstructorStageConditions.parameters with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)(holes:=holes)
    (ids:=ids)(ctors:=ctors)(sortss:=sortss)(prop:=prop)(large:=large)(checkedSorts:=checkedSorts)(ctor:=ctor)(nf:=nf);try eassumption.
  - exact(defeq phi).
  - exact(types phi).
  - exact(defeq_current phi).
  - exact(types_current phi).
  - apply nth_error_nth';rewrite <-names,length_map in hm;exact hm.
Qed.
Lemma former_apps:forall cv nf,In(cv,nf)(concat ctors)->forall phi values,
  HoleMonotonicity.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)values->
  FormerReplacementReading.FormerApplications cval1 env1 phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)
    (CurriedConstructorInstallation.frameAt C M H cval1 env1 phi ctx(w phi)(u phi)ids data(HoleMonotonicity.consList values base)).
Proof.
  intros cv nf hc phi values hv.
  apply(ReadFormerApplications.applications C M H cval0 cval1 env0 env1 ctx isorts ids data base pds
    (em_cval_congr model0)growth resolved declared sort_declared indices_declared metadata assignments p cvs(Env_find env1)holes context_run phi values).
  - apply in_concat in hc as[cs[hcs hcv]];apply In_nth_error in hcs as[m hm];apply In_nth_error in hcv as[j hj].
    destruct(proj2(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _(ctor_runs m cs hm))j cv nf hj)as[sorts[hs hrun]].
    pose proof(ConstructorGroupFacts.checkSumCtor_parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrun)as hp.
    rewrite(ConstructorReturnReading.spineFit_length V ST cval1 env1 phi _ _ _ hv);exact(proj1(InductiveBlocks.stripPis_rebuild _ _ _ _ hp)).
  - exact(parameters phi cv nf hc values hv).
Qed.
Lemma annotated:forall cv nf,In(cv,nf)(concat ctors)->forall phi values,
  HoleMonotonicity.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)values->forall m,m<k->forall d,In d(data m)->
  SourceFramedReading.On env1 model1 phi(MemberHoleFrames.accRel C M H cval1 env1 phi(w phi)k(u phi)ids(HoleMonotonicity.consList values base))
    (hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Proof.
  pose proof ctor_runs as hruns;pose proof levels as hlevels;intros cv nf hc phi values hv m hm d hd;eapply SourceConstructorAnnotations.block with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)
    (isRec:=isRec)(cvs:=cvs)(holes:=holes)(ctors:=ctors)(outs:=outs)(sortss:=sortss)(checkedSorts:=checkedSorts)
    (prop:=prop)(large:=large)(ctor:=cv)(nf:=nf);try eassumption.
  - exact(types phi).
  - exact(infer_current phi).
  - exact(sort_current phi).
  - exact(defeq phi).
  - exact(defeq_current phi).
  - exact(types_current phi).
Qed.
Lemma sized:forall cv nf,In(cv,nf)(concat ctors)->forall phi values,
  HoleMonotonicity.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)values->forall m,m<k->forall d,In d(data m)->
  FlatTelescopeAccessibility.FieldsBoundOn C M H cval1 env1 phi(w phi)
    (MemberHoleFrames.accRel C M H cval1 env1 phi(w phi)k(u phi)ids(HoleMonotonicity.consList values base))
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs d)).
Proof.
  pose proof ctor_runs as hruns;pose proof levels as hlevels;intros cv nf hc phi values hv m hm d hd;eapply SourceConstructorSizing.sized with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)
    (isRec:=isRec)(cvs:=cvs)(holes:=holes)(ctors:=ctors)(outs:=outs)(sortss:=sortss)(checkedSorts:=checkedSorts)
    (prop:=prop)(large:=large)(ctor:=cv)(nf:=nf);try eassumption.
  - exact(types phi).
  - exact(infer_current phi).
  - exact(sort_current phi).
  - exact(whnf_current phi).
  - exact(defeq phi).
  - exact(defeq_current phi).
  - exact(types_current phi).
Qed.
Definition installed:
  {out:EnvModel(InductiveBlocks.consBlockCtors(ctxNumParams ctx)ctors env1)&
    EnvironmentGrowth.Grows env1 cval1(InductiveBlocks.consBlockCtors(ctxNumParams ctx)ctors env1)(em_cval out) /\
    forall m cs,nth_error ctors m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
      Env_find(InductiveBlocks.consBlockCtors(ctxNumParams ctx)ctors env1)(cv_name cv)=Some(CICtor cv(ctxNumParams ctx)nf) /\forall phi,
      em_cval out(cv_name cv)phi=CurriedConstructorInstallation.curried C M H cval1 env1 phi ctx(w phi)(u phi)ids data base
        (FormerCheckFacts.parameters(ctxNumParams ctx)cv)m j}.
Proof.
  apply(SourceConstructorBatch.installed C M H env1 model1 ops ctx isorts ids data p cvs(Env_find env1)holes env1
    (fun m=>nth m cvs InductiveBlocks.defaultCV)prop large ctors sortss(fun m=>nth m outs[])context_run).
  - intros m hm;apply ConstructorBatchFacts.findNameIdx_nth;[exact names_unique|].
    pose proof(proj1(ConstructorGroupFacts.checkBlockCtors_items _ _ _ _ _ _ _ groups_run))as he.
    rewrite he,length_map,length_combine in hm;rewrite <-names,length_map;lia.
  - exact ctor_runs.
  - intros;exact(ConstructorBatchFacts.group_matches _ _ _ _ _ _ _ alignment _ _ H0).
  - exact levels.
  - exact ctor_unique.
  - intros cv hc phi;exact(types_current phi cv hc).
  - exact whnf_current.
  - intros;exact(ConstructorBatchFacts.data_checked _ _ _ _ _ _ _ alignment _ _ H1).
  - exact arity.
  - exact annotated.
  - exact sized.
  - exact former_apps.
  - exact OccChoice.
  - exact TupleExt.
  - exact TreeMeta.
Defined.
End Constructed.
End SourceSupportedConstructorBatch.
Print Assumptions SourceSupportedConstructorBatch.installed.
