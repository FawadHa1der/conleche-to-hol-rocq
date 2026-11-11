(** Actual constructor parameter comparisons and stored former assignments
    give the replacement readings for full nested constructor values.
    Raw and declared retained support are derived from executed guards. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenTyping FlatPosMono HoleMono HoleFrame HoleAcc FlatTeleAcc FlatBlockAccess CtorDataExtraction CtorReturn
  FormerCheckFacts FormerLookupFacts ConstructorGroupFacts ConstructorBatchFacts ConstructorBatchInstall
  CurriedFormerInstall CurriedConstructorInstall FormerReplacementReading ReadFormerApplications AcceptedMotiveRange
  ReadNameSupport DeclaredValueLevels EnvironmentGrowth SourceClaims ConstructorStageConditions AcceptedBlockMetadata AcceptedDeclaredSupport AcceptedIndexBounds AcceptedReadSupport FlatNameSupport SourceDeclaredSupport SourceRetainedTyping SourceConstructorBatch SourceConstructorAnnotations SourceConstructorSizing SourceFramedReading
  BlockRecursor SourceFrame SourceVariableBindings ParameterContextBridge AcceptedCrestContext RecordedConstructorChecks
  CoreKnot NestedRootData NestedSemanticData NestedConstructorOutputs NestedAcceptedSupport NestedDeclaredSupport
  SourceNestedSupport NestedValueRepresentation SourceInstalledResolution SourceTablePresence SourceResolveNative CachedBlockStatic.
Import ListNotations.
Unset Implicit Arguments.
Module NestedConstructorBindings.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1:Env)(model0:EnvModel env0)(model1:EnvModel env1)(mode:CheckMode)(fuel:nat)
  (rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr)
  (indexRows:list(list Level))(ids:nat->list Expr)(ctors:list(list(ConstantVal*nat)))
  (dss:list(list NestedRootData.Datum))(checkedSorts:list(list(list Level)))(sourceNp:nat)(sourceDecl:list ConstantInfo).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Local Abbreviation isorts:=(AcceptedIndexBounds.level ctx indexRows).
Local Abbreviation sortss:=(fun m=>nth m checkedSorts []).
Local Abbreviation prop:=(InductiveBlocks.bs_isProp p).
Local Abbreviation large:=(InductiveBlocks.bs_large p).
Local Abbreviation cval0:=(em_cval model0).
Local Abbreviation cval1:=(em_cval model1).
Local Abbreviation data:=(NestedSemanticData.table dss).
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
Hypothesis alignment:Forall2(Forall2(NestedRootData.Matches ops env1 ctx holes))ctors dss.
Hypothesis groups_run:checkBlockCtors ops env1 env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret(ctors,checkedSorts).
Hypothesis uniform:nestUniform ctx ctors=ret tt.
Hypothesis abs_run:checkAbsCtorSortsAll ops env1 ctx ctors(map(map(NestedConstructorOutputs.output ctx))dss)=ret tt.
Hypothesis raw:SourceInstalledResolution.Holds env0.
Hypothesis presence:SourceTablePresence.Holds env0.
Hypothesis native:SourceResolveNative.Installed env0.
Hypothesis static:CachedBlockStatic.Holds env0.
Hypothesis assignments:forall m name,nth_error(ctxNames ctx)m=Some name->forall phi,
  cval1 name phi=CurriedFormerInstallation.curried C M H cval0 env0 phi ctx(w phi)(u phi)ids data base(pds m)m.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)
  (TreeMeta:P.Meta(Accessibility.BT V)).
Lemma names:map cv_name cvs=ctxNames ctx.
Proof. exact(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ block_run context_run). Qed.
Lemma resolved:forall m,m<k->ReadNameSupport.Support env0 ctx ids data(pds m).
Proof.
  intros m bound;unfold AcceptedMotiveRange.parameters.
  eapply SourceNestedSupport.checked with(mode:=mode)(fuel:=fuel)(env1:=env1)(np:=sourceNp)(decl:=sourceDecl)
    (rawp:=rawp)(p:=p)(rec:=isRec)(cvs:=cvs)(holes:=holes)(ctors:=ctors)(sorts:=checkedSorts);try eassumption.
  apply nth_error_nth';rewrite <-names,length_map in bound;exact bound.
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
Lemma raw_framed:forall m d,In d(nth m dss[])->SourceFrame.Frame(hiAt ctx 0)(NestedRootData.crest d).
Proof.
  intros m d inside;eapply NestedAcceptedSupport.framed with(ops:=ops)(env0:=env0)(np:=sourceNp)(decl:=sourceDecl)
    (rawp:=rawp)(p:=p)(rec:=isRec)(cvs:=cvs)(holes:=holes)(ids:=ids)(ctors:=ctors)(sorts:=checkedSorts);try eassumption.
Qed.
Lemma declared:forall m,m<k->DeclaredValueLevels.Support(ctxLps ctx)ctx ids data(pds m).
Proof.
  intros m bound;apply(NestedDeclaredSupport.support ops env1 ctx holes
    (fun dep e nf run frame=>proj1(whnf_current(fun _=>0)dep e nf run frame))ctors dss alignment raw_framed abs_run ids(pds m)).
  - unfold AcceptedMotiveRange.parameters;apply(proj1(AcceptedDeclaredSupport.former _ _ _ _ _ _ _ _ _ _ _ ids
      shape_run block_run context_run index_fields m _ ltac:(apply nth_error_nth';rewrite <-names,length_map in bound;exact bound))).
  - intros q member;apply(proj2(AcceptedDeclaredSupport.former _ _ _ _ _ _ _ _ _ _ _ ids
      shape_run block_run context_run index_fields q(nth q cvs InductiveBlocks.defaultCV)ltac:(apply nth_error_nth';rewrite <-names,length_map in member;exact member))).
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
Theorem nested_apps:forall cv nf,In(cv,nf)(concat ctors)->forall phi values,
  HoleMonotonicity.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)values->
  FormerReplacementReading.FormerApplications cval1 env1 phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)
    (NestedValueRepresentation.frame C M H cval1 env1 phi ctx(w phi)(u phi)ids dss(HoleMonotonicity.consList values base)).
Proof. intros;apply NestedValueRepresentation.applications;eapply former_apps;eassumption. Qed.
End Constructed.
End NestedConstructorBindings.
Print Assumptions NestedConstructorBindings.nested_apps.
