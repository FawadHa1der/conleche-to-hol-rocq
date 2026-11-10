(** The generalized incoming-model stage retains both constructed slot
    alignments and the actual named recursor values. Every callback still
    comes from the installed checker invariant and the executed block. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenTyping FlatPosMono HoleMono HoleFrame HoleAcc FlatTeleAcc FlatBlockAccess CtorDataExtraction CtorReturn
  FormerCheckFacts FormerLookupFacts ConstructorGroupFacts ConstructorBatchFacts ConstructorBatchInstall
  CurriedFormerInstall CurriedConstructorInstall FormerReplacementReading ReadFormerApplications AcceptedMotiveRange
  ReadNameSupport DeclaredValueLevels EnvironmentGrowth SourceClaims ConstructorStageConditions AcceptedBlockMetadata AcceptedDeclaredSupport AcceptedIndexBounds AcceptedReadSupport FlatNameSupport ConstructedFormerStage SourceSupportedConstructorBatch SourceServices SourceKnot CoreKnot CoreReduction SourceTemporaryResolve SourceResolveStored SourceResolveCapabilities SourceResolveNative
  NatEquationInvariant NatWfInvariant TemporaryBasisFacts TemporarySyntaxScopes SourceLiteralInputs SourceDatumLiterals FormerLiteralSupport SourceFrame RecordedConstructorChecks AbsoluteFieldChecks BlockRecursor BlockRecCheck FlatRecordedData SourceCheckedRecursorWitness SourceLargeRecursorBatch ResolvedBlockValues ConstructorReadSupport
  SourceDeclaredSupport SourceDeclaration SourceRetainedTyping CtorCheckFacts RestrictedIndexBounds BlockPrefixPositions U4Slots RecursiveMinor GeneralTemporaryKnot GeneralTemporaryResolution GeneralConstructorKnot SourceInstalledInvariant SourceDataInvariant SourceResolveMajor SourceResolveSyntax.
From ConLeche Require Import GeneratedSlotModel GeneratedSlotList.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralRecursorWitnessStage.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping FlatPositivityMono.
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
Definition constructors_installed:EnvironmentGrowth.GrowingModel model0 env2.
Proof. exists model2;exact growth. Defined.
Lemma names_bool:Name_nodup(ctxNames ctx)=true.
Proof.
  assert(hnd:forall ns,NoDup ns->Name_nodup ns=true).
  { intros ns hn;induction hn as[|n ns hn ht ih];[reflexivity|].
    cbn[Name_nodup];rewrite ih;destruct(Name_mem n ns)eqn:he;[apply FormerCheckFacts.name_mem_true in he;contradiction|reflexivity]. }
  exact(hnd _ names_unique).
Qed.
Lemma names:map cv_name cvs=ctxNames ctx.
Proof. exact(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ block_run context_run). Qed.
Lemma read_support:forall e pds,ReadNameSupport.Support e ctx ids data pds->ResolvedBlockValues.Support e ctx ids data pds.
Proof. intros e ps[hp hi hf hr];constructor;assumption. Qed.
Lemma resolved:forall m,m<k->ResolvedBlockValues.Support env0 ctx ids data(pds m).
Proof.
  intros m hm;apply read_support.
  eapply SourceSupportedConstructorBatch.resolved with(ops:=ops)(env1:=env1)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)(holes:=holes)
    (ctors:=ctors)(outs:=outs)(checkedSorts:=checkedSorts);try eassumption.
  all:first[exact index_fields|exact old_types|exact whnf_support|exact literal_support].
Qed.
Lemma levels:forall cv nf,In(cv,nf)(concat ctors)->cv_lparams cv=ctxLps ctx.
Proof. exact(AcceptedBlockMetadata.constructor_levels _ _ _ _ _ _ _ _ _ _ _ shape_run block_run context_run _ _ groups_run). Qed.
Lemma metadata:forall m name,nth_error(ctxNames ctx)m=Some name->exists ci,
  Env_find env1 name=Some ci /\cv_lparams(toConstantVal ci)=ctxLps ctx.
Proof. exact(AcceptedBlockMetadata.metadata _ _ _ _ _ _ _ _ _ _ _ shape_run block_run context_run names_unique). Qed.
Lemma arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Proof. eapply AcceptedBlockMetadata.arity with(ops:=ops)(env0:=env0)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)(holes:=holes);eauto using index_fields. Qed.
Lemma ctor_runs:forall m cs,nth_error ctors m=Some cs->
  checkSumCtors ops env1 env1(nth m(ctxNames ctx)NAnon)(ctxLps ctx)(ctxNumParams ctx)(length(ids m))(ctxSort ctx)prop large
    (nth m cvs InductiveBlocks.defaultCV)cs=ret(cs,sortss m).
Proof. eapply AcceptedBlockMetadata.constructor_runs with(ops:=ops)(env0:=env0)(rawp:=rawp)(isRec:=isRec)(cvs:=cvs)(holes:=holes);eauto using index_fields. Qed.
Lemma sort_declared:Level_allParamsDefined(ctxLps ctx)(ctxSort ctx)=true.
Proof. exact(AcceptedDeclaredSupport.sort_defined _ _ _ _ _ _ _ _ _ _ _ shape_run block_run context_run). Qed.
Lemma declared:forall m,m<k->DeclaredValueLevels.Support(ctxLps ctx)ctx ids data(pds m).
Proof.
  intros m hm;eapply SourceSupportedConstructorBatch.declared with(model0:=model0)(ops:=ops)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)(holes:=holes)
    (ctors:=ctors)(outs:=outs)(checkedSorts:=checkedSorts)(sourceNp:=sourceNp)(sourceDecl:=sourceDecl);try eassumption.
  all:first[exact growth01|exact types|exact index_fields|exact infer_current|exact sort_current|exact whnf_current].
Qed.
Lemma ctor_support:forall cv nf,In(cv,nf)(concat ctors)->ResolvedBlockValues.Support env1 ctx ids data(FormerCheckFacts.parameters(ctxNumParams ctx)cv).
Proof.
  intros cv nf hc;apply read_support;eapply ConstructorReadSupport.support with(ops:=ops)(env0:=env0)(rawp:=rawp)(p:=p)(isRec:=isRec)
    (cvs:=cvs)(holes:=holes)(ctors:=ctors)(outs:=outs)(checkedSorts:=checkedSorts);try eassumption.
  all:first[exact old_types|exact index_fields|exact whnf_support].
Qed.
Lemma index_declared:forall m,m<k->DeclaredValueLevels.FieldsDefined(ctxLps ctx)(ids m).
Proof.
  intros m hm;apply(proj2(AcceptedDeclaredSupport.former _ _ _ _ _ _ _ _ _ _ _ ids shape_run block_run context_run index_fields
    m(nth m cvs InductiveBlocks.defaultCV)ltac:(apply nth_error_nth';rewrite <-names,length_map in hm;exact hm))).
Qed.
Lemma ctor_declared:forall cv nf,In(cv,nf)(concat ctors)->DeclaredValueLevels.Support(ctxLps ctx)ctx ids data(FormerCheckFacts.parameters(ctxNumParams ctx)cv).
Proof.
  intros cv nf hc;apply(SourceDeclaredSupport.support env1 ops ctx holes ctors outs dss alignment
    (SourceRetainedTyping.normal_frame C M H env1 model1(fun _=>0)ops(whnf_current(fun _=>0)))raw_framed abs_run).
  - apply in_concat in hc as[cs[hcs hcv]];apply In_nth_error in hcs as[m hm];apply In_nth_error in hcv as[j hj].
    destruct(proj2(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _(ctor_runs m cs hm))j cv nf hj)as[us[hu hr]].
    pose proof(SourceDeclaration.checked_scope ops env1 cv(proj1(proj2(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr))))as[hd hb].
    rewrite(levels cv nf ltac:(apply in_concat;exists cs;split;[eapply nth_error_In;exact hm|eapply nth_error_In;exact hj]))in hd.
    exact(proj1(RestrictedIndexBounds.strip_defined _ _ _ _(ConstructorGroupFacts.checkSumCtor_parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr)_ hd)).
  - exact index_declared.
Qed.
Variables(g:ClassGen)(pre:list Expr)(rd:ClassRead)(initial ms:list TargetMajor)(formerTys:list Expr)
  (block:list ConstantInfo)(gens:list ConstantVal)(out:list(ConstantVal*(TargetMajor*list Expr))).
Hypothesis gen_params:genParams g=ctxParams ctx.
Hypothesis gen_np:genNumParams g=ctxNumParams ctx.
Hypothesis prefix_run:prefixBinders g=Some pre.
Hypothesis gen_classes:genClasses g=ms.
Hypothesis gen_slots:genSlots g=readSlots rd.
Hypothesis classes_run:checkBlockClasses ops env1 p(ctxParams ctx)ctors=ret(rd,initial).
Hypothesis normals_run:classesNfs ops env2 p(map cv_type cvs)(FlatRecordedData.block ctx ctors dss)initial=ret ms.
Hypothesis classctors_run:classesCtors ops env2 p(map cv_type cvs)rd ms 0 ms=ret(genCtors g).
Hypothesis gen_types:genFormerTys g=formerTys.
Hypothesis former_types:resultMapM(classFormerTy env2 cvs)ms=ret formerTys.
Hypothesis prefix_eq:genPrefix g=pre.
Hypothesis prefix_scope:ConstructorU4Slots.FieldsScoped 0 pre.
(** Constructor-stage source services are derived from the actual knot.
    Accepted nullary signatures supply its structure-eta capability. *)
Definition calls2 phi:SourceKnot.Sound env2 model2 phi(CoreKnot.pureKnot mode fuel).
Proof.
  exact(GeneralConstructorKnot.sound C M H env0 env1 model0 mode fuel sourceNp sourceDecl rawp p cvs ctx holes
    ctors outs dss checkedSorts indexRows shape_run block_run context_run names_unique old verified groups_run alignment
    model2 growth12(fun m cs hm j cv nf hj=>proj1(constructors m cs hm j cv nf hj))phi mode fuel verified).
Defined.
Definition infer_calls phi e ty(hr:opInfer ops env2 0 e=ret ty):SourceClaims.Full env2 model2 phi 0 e ty:=
  SourceServices.infer env2 model2(CoreKnot.pureKnot mode fuel)calls2 phi 0 e ty hr.
Definition sort_calls phi ty s(hr:opEnsureSort ops env2 0 ty=ret s):SourceClaims.Red env2 model2 phi 0 ty(ESort s):=
  SourceServices.sort env2 model2(CoreKnot.pureKnot mode fuel)calls2 phi 0 ty s hr.
Hypothesis pins:targetRecPins p block=ret tt.
Hypothesis types_run:classRecTysOk ops env2 g(InductiveBlocks.blockK p)(InductiveBlocks.bs_recs p)
  (map InductiveBlocks.rs_cvR(InductiveBlocks.bs_recs p))(readClasses rd)=ret gens.
Hypothesis rules_run:classRecsRulesOk ops env2(classFeR p ms gens(readClasses rd)env2)g
  (classRecOf(readClasses rd)gens)gens(readClasses rd)=ret out.
Hypothesis flat_targets:forall rc,In rc(InductiveBlocks.bs_recs p)->InductiveBlocks.rs_tgt rc<InductiveBlocks.blockK p.
Hypothesis index_run:checkBlockIdxSorts ops env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret indexRows.
Variable nested:bool.
Hypothesis gen_run:genRecCheck ops env2 p nested(ctxParams ctx)(FlatRecordedData.block ctx ctors dss)rd initial cvs block=ret out.
Hypothesis gen_level:genElim g=structElimLevel(InductiveBlocks.bs_elim p)(InductiveBlocks.bs_large p).
Theorem recursors_installed:exists sss:list(list(list RecursiveMinor.Slot)),
  (forall m j d,m<k->nth_error(data m)j=Some d->forall c cs cv nf recorded x,
    nth_error ctors m=Some cs->nth_error cs j=Some(cv,nf)->majorMember(nth c ms defaultMajor)=Some m->
    ConstructorDataExtraction.DatumMatches ops env1 ctx holes(cv,nf)recorded d->
    classCtorOf ops env2 p(map cv_type cvs)rd ms c(cv,nf)=ret x->
    Forall2(GeneratedSlotModel.Matches ctx ids d ms)(GeneratedSlotList.rows x)(nth j(nth m sss[])[])) /\
  SourceLargeRecursorBatch.Result C M H env1 env2 model1 model2 p ctx g pre isorts ids dss base ctors
    (fun m j=>nth j(nth m sss[])[])env2 model2 0 out.
Proof.
  eapply SourceCheckedRecursorWitness.installed with(env0:=env0)(model0:=model0)(rawp:=rawp)(isRec:=isRec)(cvs:=cvs)(holes:=holes)
    (outs:=outs)(sortss:=sortss)(rd:=rd)(initial:=initial)(ms:=ms)(prop:=prop)(large:=large)(formerTys:=formerTys)(block:=block)(gens:=gens)(checkedSorts:=checkedSorts)(nested:=nested)(guardBlock:=block)(guardOut:=out);
    try eassumption;try reflexivity.
  all:first[exact growth01|exact growth12|exact defeq|exact types|exact resolved|exact declared|exact sort_declared|exact metadata|
    exact assignments|apply FormerCheckFacts.name_nodup_true;exact ctor_unique|exact names_bool|exact ctor_runs|exact levels|
    exact ctor_support|exact ctor_declared|exact constructors|exact defeq_current|exact types_current|exact whnf_current|exact arity|
    exact index_fields|exact infer_current|exact sort_current|exact infer_calls|exact sort_calls].
Qed.
End Stage.
End GeneralRecursorWitnessStage.
Print Assumptions GeneralRecursorWitnessStage.recursors_installed.
