(** Recover the semantic readings of the retained construction directly
    from the incoming installed foundation and the actual accepted block.
    The construction result supplies the first model's checked services;
    raw name support is proved separately from semantic denotation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockTail OpenTyping FlatPosMono HoleMono HoleFrame
  FlatBlockAccess CtorDataExtraction FormerCheckFacts FormerLookupFacts ConstructorGroupFacts
  ConstructorBatchFacts ReadFormerApplications AcceptedMotiveRange ReadNameSupport DeclaredValueLevels
  EnvironmentGrowth SourceClaims NestedPassFacts NestedConstructorConstruction SourceSupportedConstructorBatch
  AcceptedBlockMetadata AcceptedDeclaredSupport AcceptedIndexBounds AcceptedReadSupport FlatNameSupport
  SourceDeclaredSupport SourceRetainedTyping SourceServices SourceDeclaration CoreKnot
  SourceResolveStored SourceResolveMajor SourceResolveSyntax SourceResolveCapabilities SourceResolveNative
  NatEquationInvariant NatWfInvariant TemporaryBasisFacts SourceLiteralInputs SourceDatumLiterals FormerLiteralSupport
  SourceFrame RecordedConstructorChecks AbsoluteFieldChecks GeneralTemporaryResolution SourceInstalledInvariant
  SourceInstalledResolution SourceDataInvariant SourceModelExtension SourceLevelInstance SourceProjectionInvariant SourceProjectionTypes
  CurriedFormerInstall CurriedConstructorInstall SourceFramedReading FlatTeleAcc SourceConstructorAnnotations SourceConstructorSizing
  ConstructorStageConditions FormerReplacementReading CtorReturn UnitlikeIndexShape SourceSignedFoundation SourceStoredFoundation
  SourceFoundation SourceKnot NestedStageReadings NestedSemanticData.
Import ListNotations.
Unset Implicit Arguments.
Module NestedFinalReadings.
Import BlockInstallation BlockPositivity UniformBlockInstall OpenTyping FlatPositivityMono.
Section Readings.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:NestedConstructorConstruction.Result C M H env old mode fuel decl rawp q out.
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl rawp q out result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl rawp q out result).
Local Abbreviation dss:=(NestedConstructorConstruction.data C M H env old mode fuel decl rawp q out result).
Local Abbreviation indexRows:=(NestedConstructorConstruction.index_rows C M H env old mode fuel decl rawp q out result).
Local Abbreviation model1:=(NestedConstructorConstruction.first C M H env old mode fuel decl rawp q out result).
Variable final:EnvModel out.
Hypothesis final_growth:SourceModelExtension.Holds
  (InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q))
  (em_cval(NestedConstructorConstruction.middle C M H env old mode fuel decl rawp q out result))out(em_cval final).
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
Local Abbreviation data:=(NestedSemanticData.table dss).
Local Abbreviation base:=(fun _:nat=>P.empty C M).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation w phi:=(Level_eval phi(ctxSort ctx)).
Local Abbreviation u phi:=(fun m=>Level_eval phi(isorts m)).
Local Abbreviation pds:=(AcceptedMotiveRange.parameters cvs ctx).
Local Definition facts:=NestedConstructorConstruction.source C M H env old mode fuel decl rawp q out result.
Local Definition block_run:=NestedPassFacts.formers _ _ _ _ _ _ _ facts.
Local Definition context_run:=NestedPassFacts.context _ _ _ _ _ _ _ facts.
Local Definition alignment:=NestedPassFacts.alignment _ _ _ _ _ _ _ facts.
Local Definition groups_run:=NestedPassFacts.groups _ _ _ _ _ _ _ facts.
Local Definition abs_run:=NestedPassFacts.absolute _ _ _ _ _ _ _ facts.
Local Definition growth:=NestedConstructorConstruction.first_growth C M H env old mode fuel decl rawp q out result.
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some rawp.
Variable prior:SourceSignedFoundation.State C M H env old.
Local Definition installed:=SourceFoundation.semantic C M H env old
  (SourceStoredFoundation.foundation C M H env old(SourceSignedFoundation.stored C M H env old prior)).
Hypothesis verified:verifiedChecks mode=true.

Lemma names:map cv_name cvs=ctxNames ctx.
Proof. exact(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ block_run context_run). Qed.
Lemma names_unique:NoDup(ctxNames ctx).
Proof. apply NestedStageReadings.names_unique. Qed.
Local Definition calls0 phi:=SourceInstalledInvariant.core C M H env old installed phi fuel mode verified.
Definition types phi cv hc rho:=SourceServices.checked_type env old(CoreKnot.pureKnot mode fuel)calls0 cv hc phi rho.
Definition defeq:=SourceServices.defeq env old(CoreKnot.pureKnot mode fuel)calls0.
Local Definition current phi:=NestedConstructorConstruction.first_calls C M H env old mode fuel decl rawp q out result phi mode fuel verified.
Definition infer_current:=SourceServices.infer env1 model1(CoreKnot.pureKnot mode fuel)current.
Definition sort_current:=SourceServices.sort env1 model1(CoreKnot.pureKnot mode fuel)current.
Definition normal phi:=SourceKnot.whnf_sound env1 model1 phi(CoreKnot.pureKnot mode fuel)(current phi).
Definition equal_current:=SourceServices.defeq env1 model1(CoreKnot.pureKnot mode fuel)current.
Definition types_current phi cv hc rho:=SourceServices.checked_type env1 model1(CoreKnot.pureKnot mode fuel)current cv hc phi rho.
Lemma index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Proof. intros m cv hc;cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV hc);reflexivity. Qed.
Lemma resolved:forall m,m<k->ReadNameSupport.Support env ctx ids data(pds m).
Proof. eapply NestedStageReadings.resolved with(sourceNp:=sourceNp)(decl:=decl);eassumption. Qed.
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
Proof. eapply NestedStageReadings.declared with(sourceNp:=sourceNp)(decl:=decl);eassumption. Qed.
Lemma assignments:forall m name,nth_error(ctxNames ctx)m=Some name->forall phi,
  cval1 name phi=CurriedFormerInstallation.curried C M H cval0 env phi ctx(w phi)(u phi)ids data base(pds m)m.
Proof. exact(NestedConstructorConstruction.former_values C M H env old mode fuel decl rawp q out result). Qed.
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
  - exact(SourceModelExtension.grows _ _ _ _(NestedConstructorConstruction.middle_growth C M H env old mode fuel decl rawp q out result)).
  - exact final_growth.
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
End NestedFinalReadings.
Print Assumptions NestedFinalReadings.final_former_read.
