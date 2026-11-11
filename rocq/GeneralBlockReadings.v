(** Recover the semantic readings of the retained construction directly
    from the incoming installed foundation and the actual accepted block.
    The construction result supplies the first model's checked services;
    raw name support is proved separately from semantic denotation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockTail OpenTyping FlatPosMono HoleMono HoleFrame
  FlatBlockAccess CtorDataExtraction FormerCheckFacts FormerLookupFacts ConstructorGroupFacts
  ConstructorBatchFacts ReadFormerApplications AcceptedMotiveRange ReadNameSupport DeclaredValueLevels
  EnvironmentGrowth SourceClaims SourceFlatPassWitness GeneralBlockConstruction SourceSupportedConstructorBatch
  AcceptedBlockMetadata AcceptedDeclaredSupport AcceptedIndexBounds AcceptedReadSupport FlatNameSupport
  SourceDeclaredSupport SourceRetainedTyping SourceServices SourceDeclaration CoreKnot
  SourceResolveStored SourceResolveMajor SourceResolveSyntax SourceResolveCapabilities SourceResolveNative
  NatEquationInvariant NatWfInvariant TemporaryBasisFacts SourceLiteralInputs SourceDatumLiterals FormerLiteralSupport
  SourceFrame RecordedConstructorChecks AbsoluteFieldChecks GeneralTemporaryResolution SourceInstalledInvariant
  SourceInstalledResolution SourceDataInvariant SourceModelExtension SourceLevelInstance SourceProjectionInvariant SourceProjectionTypes
  CurriedFormerInstall CurriedConstructorInstall SourceFramedReading FlatTeleAcc SourceConstructorAnnotations SourceConstructorSizing
  ConstructorStageConditions FormerReplacementReading CtorReturn UnitlikeIndexShape.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralBlockReadings.
Import BlockInstallation BlockPositivity UniformBlockInstall OpenTyping FlatPositivityMono.
Section Readings.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:GeneralBlockConstruction.Result C M H env old ops rawp q out.
Local Abbreviation ctx:=(GeneralBlockConstruction.context C M H env old ops rawp q out result).
Local Abbreviation holes:=(GeneralBlockConstruction.holes C M H env old ops rawp q out result).
Local Abbreviation outs:=(GeneralBlockConstruction.outputs C M H env old ops rawp q out result).
Local Abbreviation dss:=(GeneralBlockConstruction.data C M H env old ops rawp q out result).
Local Abbreviation indexRows:=(GeneralBlockConstruction.index_rows C M H env old ops rawp q out result).
Local Abbreviation model1:=(GeneralBlockConstruction.first C M H env old ops rawp q out result).
Local Abbreviation final:=(GeneralBlockConstruction.final C M H env old ops rawp q out result).
Local Abbreviation cval0:=(em_cval old).
Local Abbreviation cval1:=(em_cval model1).
Local Abbreviation env1:=(passEnv q).
Local Abbreviation p:=(passShape q).
Local Abbreviation cvs:=(passFormers q).
Local Abbreviation ctors:=(passCtors q).
Local Abbreviation checkedSorts:=(passSorts q).
Local Abbreviation isRec:=(InductiveBlocks.blockRawRec rawp).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV)).
Local Abbreviation isorts:=(AcceptedIndexBounds.level ctx indexRows).
Local Abbreviation data:=(fun m=>nth m dss []).
Local Abbreviation base:=(fun _:nat=>P.empty C M).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation w phi:=(Level_eval phi(ctxSort ctx)).
Local Abbreviation u phi:=(fun m=>Level_eval phi(isorts m)).
Local Abbreviation pds:=(AcceptedMotiveRange.parameters cvs ctx).
Local Definition facts:=GeneralBlockConstruction.source C M H env old ops rawp q out result.
Local Definition block_run:=SourceFlatPassWitness.formers _ _ _ _ _ _ _ _ facts.
Local Definition context_run:=SourceFlatPassWitness.context _ _ _ _ _ _ _ _ facts.
Local Definition alignment:=SourceFlatPassWitness.alignment _ _ _ _ _ _ _ _ facts.
Local Definition groups_run:=SourceFlatPassWitness.groups _ _ _ _ _ _ _ _ facts.
Local Definition abs_run:=SourceFlatPassWitness.absolute _ _ _ _ _ _ _ _ facts.
Local Definition growth:=GeneralBlockConstruction.first_growth C M H env old ops rawp q out result.
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some rawp.
Hypothesis installed:SourceInstalledInvariant.Holds C M H env old.
Hypothesis resolution:SourceInstalledResolution.Holds env.
Hypothesis verified:verifiedChecks mode=true.
Hypothesis accepted:checkBlock ops env decl rawp=ret out.
Lemma names_unique:NoDup(ctxNames ctx).
Proof.
  destruct(checkBlock_run _ _ _ _ _ accepted)as[hc[hn rest]].
  exact(SourceFlatPassWitness.names_unique _ _ _ _ _ _ _ _ facts hn).
Qed.
Local Definition calls0 phi:=SourceInstalledInvariant.core C M H env old installed phi fuel mode verified.
Definition types phi cv hc rho:=SourceServices.checked_type env old(CoreKnot.pureKnot mode fuel)calls0 cv hc phi rho.
Definition defeq:=SourceServices.defeq env old(CoreKnot.pureKnot mode fuel)calls0.
Definition infer_current:=GeneralBlockConstruction.infer_first C M H env old ops rawp q out result.
Definition sort_current:=GeneralBlockConstruction.sort_first C M H env old ops rawp q out result.
Definition normal:=GeneralBlockConstruction.normal_first C M H env old ops rawp q out result.
Definition equal_current:=GeneralBlockConstruction.equal_first C M H env old ops rawp q out result.
Definition types_current phi cv hc rho:=SourceDeclaration.closed_type_sound env1 model1 ops
  (fun ph=>infer_current ph 0)(fun ph=>sort_current ph 0)cv hc phi rho.
Lemma index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Proof. intros m cv hc;cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV hc);reflexivity. Qed.
Local Definition old_stored:=SourceInstalledResolution.stored env resolution.
Local Definition old_types:=SourceResolveStored.types env old_stored.
Lemma native1:SourceResolveNative.Installed env1.
Proof.
  apply(SourceResolveCapabilities.certified env1 model1).
  - apply(NatEquationInvariant.conservative env old env1 model1 growth).
    + intros c hc hs;exact(TemporaryBasisFacts.native ops env env1 rawp p isRec cvs block_run c hs).
    + exact(SourceInstalledInvariant.structural C M H env old installed).
  - apply(NatWfInvariant.conservative env old env1 model1 growth).
    + intros c hc hs;exact(TemporaryBasisFacts.native ops env env1 rawp p isRec cvs block_run c hs).
    + exact(SourceInstalledInvariant.wf C M H env old installed).
Qed.
Lemma whnf_support:forall dep e nf,opWhnf ops env1 dep e=ret nf->constsResolve env1 e=true->constsResolve env1 nf=true.
Proof.
  exact(GeneralTemporaryResolution.whnf ops env env1 cval0 cval1 rawp p isRec cvs block_run growth old_stored
    (SourceInstalledResolution.heads env resolution)(SourceInstalledResolution.projections env resolution)
    (SourceDataInvariant.table_presence _ _ (SourceInstalledInvariant.data C M H env old installed))native1 fuel mode).
Qed.
Lemma raw_framed:forall m d,In d(data m)->SourceFrame.Frame(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Proof.
  intros m d hd;eapply SourceSupportedConstructorBatch.raw_framed with(env0:=env)(model0:=old)(model1:=model1)(ids:=ids)(dss:=dss)(rawp:=rawp)(p:=p)
    (isRec:=isRec)(cvs:=cvs)(holes:=holes)(ctors:=ctors)(outs:=outs)(checkedSorts:=checkedSorts)(sourceNp:=sourceNp)(sourceDecl:=decl).
  all:first[eassumption|exact block_run|exact context_run|exact names_unique|exact growth|exact types|exact index_fields|
    exact infer_current|exact sort_current|exact alignment|exact groups_run].
Qed.
Lemma literal_inputs:forall dep e ty,opInfer ops env1 dep e=ret ty->SourceLiteralInputs.guarded env1 e=true.
Proof. exact(SourceLiteralInputs.full fuel mode env1). Qed.
Lemma normal_frames:forall dep e nf,opWhnf ops env1 dep e=ret nf->SourceFrame.Frame dep e->
  SourceFrame.Frame dep nf /\SourceFrame.LeavesSub nf e.
Proof. intros dep e nf hr hf;destruct(normal(fun _=>0)dep e nf hr hf)as[hn[hl rest]];auto. Qed.
Lemma literal_support:forall m d,In d(data m)->forall e,
  In e(FlatBlockAccessibility.normalFields ctx d++FlatBlockAccessibility.resultIndices ctx d)->FlatNameSupport.literals env e=true.
Proof.
  intros m d hd e he;destruct(RecordedConstructorChecks.datum _ _ _ _ _ _ _ alignment m d hd)
    as[cs[os[j[cv[nf[recorded[hc[ho[hj[hout hdata]]]]]]]]]].
  apply(SourceLiteralInputs.old_literals e env env1).
  - exact(FormerLiteralSupport.nat_guard_old ops env env1 rawp p isRec cvs ctx holes block_run context_run names_unique old_types).
  - exact(FormerLiteralSupport.str_guard_old ops env env1 rawp p isRec cvs ctx holes block_run context_run names_unique old_types).
  - exact(SourceDatumLiterals.datum ops env1 literal_inputs normal_frames ctx holes cs os j cv nf recorded d hdata(raw_framed m d hd)
      (AbsoluteFieldChecks.group _ _ _ _ _ abs_run m cs os hc ho)hj hout e he).
Qed.
Lemma names:map cv_name cvs=ctxNames ctx.
Proof. exact(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ block_run context_run). Qed.
Lemma resolved:forall m,m<k->ReadNameSupport.Support env ctx ids data(pds m).
Proof.
  intros m hm;unfold AcceptedMotiveRange.parameters.
  eapply AcceptedReadSupport.support with(ops:=ops)(env1:=env1)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)(holes:=holes)
    (ctors:=ctors)(outs:=outs)(checkedSorts:=checkedSorts).
  all:first[eassumption|exact block_run|exact context_run|exact names_unique|exact old_types|exact whnf_support|exact literal_support|
    exact index_fields|exact alignment|exact groups_run|apply nth_error_nth';rewrite <-names,length_map in hm;exact hm].
Qed.
Lemma metadata:forall m name,nth_error(ctxNames ctx)m=Some name->exists ci,
  Env_find env1 name=Some ci /\cv_lparams(toConstantVal ci)=ctxLps ctx.
Proof. exact(AcceptedBlockMetadata.metadata _ _ _ _ _ _ _ _ _ _ _ shape block_run context_run names_unique). Qed.
Lemma arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Proof. eapply AcceptedBlockMetadata.arity with(ops:=ops)(env0:=env)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)(holes:=holes);
  first[eassumption|exact shape|exact block_run|exact context_run|exact names_unique|exact index_fields]. Qed.
Lemma ctor_runs:forall m cs,nth_error ctors m=Some cs->
  checkSumCtors ops env1 env1(nth m(ctxNames ctx)NAnon)(ctxLps ctx)(ctxNumParams ctx)(length(ids m))(ctxSort ctx)
    (InductiveBlocks.bs_isProp p)(InductiveBlocks.bs_large p)(nth m cvs InductiveBlocks.defaultCV)cs=ret(cs,nth m checkedSorts[]).
Proof. eapply AcceptedBlockMetadata.constructor_runs with(ops:=ops)(env0:=env)(rawp:=rawp)(isRec:=isRec)(cvs:=cvs)(holes:=holes);
  first[eassumption|exact shape|exact block_run|exact context_run|exact names_unique|exact index_fields|exact groups_run]. Qed.
Lemma levels:forall cv nf,In(cv,nf)(concat ctors)->cv_lparams cv=ctxLps ctx.
Proof. exact(AcceptedBlockMetadata.constructor_levels _ _ _ _ _ _ _ _ _ _ _ shape block_run context_run _ _ groups_run). Qed.
Lemma sort_declared:Level_allParamsDefined(ctxLps ctx)(ctxSort ctx)=true.
Proof. exact(AcceptedDeclaredSupport.sort_defined _ _ _ _ _ _ _ _ _ _ _ shape block_run context_run). Qed.
Lemma indices_declared:forall m,m<k->Level_allParamsDefined(ctxLps ctx)(isorts m)=true.
Proof. intros;apply AcceptedIndexBounds.level_defined. Qed.
Lemma declared:forall m,m<k->DeclaredValueLevels.Support(ctxLps ctx)ctx ids data(pds m).
Proof.
  intros m hm;apply(SourceDeclaredSupport.support env1 ops ctx holes ctors outs dss
    alignment(SourceRetainedTyping.normal_frame C M H env1 model1(fun _=>0)ops(normal(fun _=>0)))raw_framed abs_run ids(pds m)).
  - unfold AcceptedMotiveRange.parameters;apply(proj1(AcceptedDeclaredSupport.former _ _ _ _ _ _ _ _ _ _ _ ids
      shape block_run context_run index_fields m _ ltac:(apply nth_error_nth';rewrite <-names,length_map in hm;exact hm))).
  - intros j hj;apply(proj2(AcceptedDeclaredSupport.former _ _ _ _ _ _ _ _ _ _ _ ids
      shape block_run context_run index_fields j(nth j cvs InductiveBlocks.defaultCV)ltac:(apply nth_error_nth';rewrite <-names,length_map in hj;exact hj))).
Qed.
Lemma assignments:forall m name,nth_error(ctxNames ctx)m=Some name->forall phi,
  cval1 name phi=CurriedFormerInstallation.curried C M H cval0 env phi ctx(w phi)(u phi)ids data base(pds m)m.
Proof. exact(GeneralBlockConstruction.former_values C M H env old ops rawp q out result). Qed.
Lemma checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env1 ctx d.
Proof. intros m hm d hd;exact(ConstructorBatchFacts.data_checked _ _ _ _ _ _ _ alignment m d hd). Qed.
Lemma parameters:forall phi ctor nf,In(ctor,nf)(concat ctors)->forall values,
  HoleMonotonicity.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)ctor)values->
  forall m,m<k->HoleMonotonicity.SpineFit cval1 env1 phi base(pds m)values.
Proof.
  intros phi ctor nf hc values hv m hm;unfold AcceptedMotiveRange.parameters.
  eapply ConstructorStageConditions.parameters with(env0:=env)(model0:=old)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)(holes:=holes)
    (ids:=ids)(ctors:=ctors)(sortss:=fun r=>nth r checkedSorts[])(prop:=InductiveBlocks.bs_isProp p)
    (large:=InductiveBlocks.bs_large p)(checkedSorts:=checkedSorts)(ctor:=ctor)(nf:=nf).
  all:first[eassumption|exact block_run|exact context_run|exact names_unique|exact growth|exact(defeq phi)|exact(types phi)|
    exact index_fields|exact(equal_current phi)|exact(types_current phi)|exact ctor_runs|exact levels|exact groups_run|
    apply nth_error_nth';rewrite <-names,length_map in hm;exact hm].
Qed.
Theorem former_apps:forall cv nf,In(cv,nf)(concat ctors)->forall phi values,
  HoleMonotonicity.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)values->
  FormerReplacementReading.FormerApplications cval1 env1 phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)
    (CurriedConstructorInstallation.frameAt C M H cval1 env1 phi ctx(w phi)(u phi)ids data(HoleMonotonicity.consList values base)).
Proof.
  intros cv nf hc phi values hv.
  apply(ReadFormerApplications.applications C M H cval0 cval1 env env1 ctx isorts ids data base pds
    (em_cval_congr old)growth resolved declared sort_declared indices_declared metadata assignments p cvs(Env_find env1)holes context_run phi values).
  - apply in_concat in hc as[cs[hcs hcv]];apply In_nth_error in hcs as[m hm];apply In_nth_error in hcv as[j hj].
    destruct(proj2(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _(ctor_runs m cs hm))j cv nf hj)as[sorts[hs hrun]].
    pose proof(ConstructorGroupFacts.checkSumCtor_parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrun)as hp.
    rewrite(ConstructorReturnReading.spineFit_length V ST cval1 env1 phi _ _ _ hv);exact(proj1(InductiveBlocks.stripPis_rebuild _ _ _ _ hp)).
  - exact(parameters phi cv nf hc values hv).
Qed.
Theorem annotated:forall phi cv nf,In(cv,nf)(concat ctors)->forall values,
  HoleMonotonicity.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)values->forall m,m<k->forall d,In d(data m)->
  SourceFramedReading.On env1 model1 phi(MemberHoleFrames.accRel C M H cval1 env1 phi(w phi)k(u phi)ids(HoleMonotonicity.consList values base))
    (hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Proof.
  intros phi cv nf hc values hv m hm d hd;eapply SourceConstructorAnnotations.block with(env0:=env)(model0:=old)(rawp:=rawp)(p:=p)
    (isRec:=isRec)(cvs:=cvs)(holes:=holes)(ctors:=ctors)(outs:=outs)(sortss:=fun r=>nth r checkedSorts[])(checkedSorts:=checkedSorts)
    (prop:=InductiveBlocks.bs_isProp p)(large:=InductiveBlocks.bs_large p)(ctor:=cv)(nf:=nf).
  all:first[eassumption|exact block_run|exact context_run|exact names_unique|exact growth|exact(types phi)|exact index_fields|
    exact(infer_current phi)|exact(sort_current phi)|exact(defeq phi)|exact(equal_current phi)|exact(types_current phi)|
    exact alignment|exact ctor_runs|exact levels|exact groups_run].
Qed.
Theorem sized:forall phi cv nf,In(cv,nf)(concat ctors)->forall values,
  HoleMonotonicity.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)values->forall m,m<k->forall d,In d(data m)->
  FlatTelescopeAccessibility.FieldsBoundOn C M H cval1 env1 phi(w phi)
    (MemberHoleFrames.accRel C M H cval1 env1 phi(w phi)k(u phi)ids(HoleMonotonicity.consList values base))
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs d)).
Proof.
  intros phi cv nf hc values hv m hm d hd;eapply SourceConstructorSizing.sized with(env0:=env)(model0:=old)(rawp:=rawp)(p:=p)
    (isRec:=isRec)(cvs:=cvs)(holes:=holes)(ctors:=ctors)(outs:=outs)(sortss:=fun r=>nth r checkedSorts[])(checkedSorts:=checkedSorts)
    (prop:=InductiveBlocks.bs_isProp p)(large:=InductiveBlocks.bs_large p)(ctor:=cv)(nf:=nf).
  all:first[eassumption|exact block_run|exact context_run|exact names_unique|exact growth|exact(types phi)|exact index_fields|
    exact(infer_current phi)|exact(sort_current phi)|exact(normal phi)|exact(defeq phi)|exact(equal_current phi)|exact(types_current phi)|
    exact alignment|exact ctor_runs|exact levels|exact groups_run|exact abs_run].
Qed.
Theorem parameter_length:forall m,m<k->length(pds m)=ctxNumParams ctx.
Proof. exact(UnitlikeIndexShape.parameters_length ops env env1 rawp p isRec cvs ctx holes block_run context_run). Qed.
Theorem former_read:forall phi us m name,nth_error(ctxNames ctx)m=Some name->length us=length(ctxLps ctx)->forall rho,
  interp cval1 env1 phi rho(EConst name us)=
  let psi:=UniverseCompare.substFn phi(ctxLps ctx)us in
  CurriedFormerInstallation.curried C M H cval1 env1 psi ctx(w psi)(u psi)ids data base(pds m)m.
Proof.
  intros phi us m name hn hlen rho;destruct(metadata m name hn)as[ci[hc hl]].
  transitivity(interp cval1 env1(UniverseCompare.substFn phi(ctxLps ctx)us)rho(EConst name(map LParam(ctxLps ctx)))).
  - exact(SourceLevelInstance.constant cval1 env1(em_cval_congr model1)name ci hc _ hl us phi rho hlen).
  - exact(ReadFormerApplications.constant_read C M H cval0 cval1 env env1 ctx isorts ids data base pds
      (em_cval_congr old)growth resolved declared sort_declared indices_declared metadata assignments _ m name hn rho).
Qed.
Theorem first_extension:SourceModelExtension.Holds env1 cval1 out(em_cval final).
Proof.
  eapply SourceModelExtension.trans.
  - exact(SourceModelExtension.grows _ _ _ _(GeneralBlockConstruction.middle_growth C M H env old ops rawp q out result)).
  - exact(GeneralBlockConstruction.final_growth C M H env old ops rawp q out result).
Qed.
Theorem final_former_read:forall phi us m name,nth_error(ctxNames ctx)m=Some name->length us=length(ctxLps ctx)->
  SourceProjectionTypes.head(em_cval final)out phi name us=
  let psi:=UniverseCompare.substFn phi(ctxLps ctx)us in
  CurriedFormerInstallation.curried C M H cval1 env1 psi ctx(w psi)(u psi)ids data base(pds m)m.
Proof.
  intros phi us m name hn hlen;destruct(metadata m name hn)as[ci[hc hl]].
  rewrite(SourceProjectionInvariant.head env1 cval1 out(em_cval final)first_extension name ci hc).
  exact(former_read phi us m name hn hlen(fun _=>pt)).
Qed.
End Readings.
End GeneralBlockReadings.
Print Assumptions GeneralBlockReadings.final_former_read.
