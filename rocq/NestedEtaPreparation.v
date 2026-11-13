(** Eta fabrication from the actual nested construction remains a graded
    source reduction in every future environment extension. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockTail OpenTyping FlatPosMono HoleMono HoleFrame HoleAcc FlatTeleAcc
  FlatBlockAccess FlatBlockValues CtorDataExtraction FormerCheckFacts FormerLookupFacts ConstructorGroupFacts
  ConstructorBatchFacts AcceptedMotiveRange AcceptedIndexBounds CurriedFormerInstall CurriedConstructorInstall
  NestedPassFacts NestedConstructorConstruction NestedFinalReadings SourceInstalledInvariant SourceInstalledResolution
  SourceServices SourceDeclaration SourceClaims CoreKnot SourceProjectionTypes SourceProjectionReading SourceProjectionInvariant
  SourceStructureRows SourceStructureFormer SourceStructureParameters SourceCarrierShape SourceRawConstructorPayload
  SourceProjectionConstructor SourceTableVisible SourceTableEntries SourceModelExtension SourceFramedReading
  BlockHoleFacts CtorCheckFacts AcceptedMinorReadings UnitlikeIndexShape ConstructorDecoding IndexedCtor TupleTower
  NestedConstructedFields SourceResolutionExtension SourceTableModel BlockProjectionScopes TemporarySyntaxScopes SourceDataInvariant
  MajorPreparation SpineModel FormerReplacementReading SourceEtaValues SourceEtaInvariant NullaryValueEta
  NestedBlockEtaTargets NestedStructurePayload NestedConstructorReading SourceEtaRows SourceTelescopeExtension
  SourceStructureReconstruction FittedParameterEquality CtorReturn SourceComparisonValues SourceSignedFoundation SourceStoredFoundation SourceFoundation SourceKnot NestedSemanticData NestedStageReadings.
From ConLeche Require Import NestedEtaFabrication SourceEtaFabrication CoreReduction.
Import ListNotations.
Unset Implicit Arguments.
Module NestedEtaPreparation.
Import BlockInstallation BlockPositivity UniformBlockInstall OpenTyping FlatPositivityMono.
Local Opaque InductiveBlocks.levelIsProp.
Section Eta.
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
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl rawp q out result).
Variable final:EnvModel out.
Hypothesis final_growth:SourceModelExtension.Holds
  (InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q))
  (em_cval(NestedConstructorConstruction.middle C M H env old mode fuel decl rawp q out result))out(em_cval final).
Local Abbreviation cval:=(em_cval first).
Local Abbreviation env1:=(passEnv q).
Local Abbreviation p:=(passShape q).
Local Abbreviation cvs:=(passFormers q).
Local Abbreviation ctors:=(passCtors q).
Local Abbreviation sortss:=(passSorts q).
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
Local Definition growth:=NestedConstructorConstruction.first_growth C M H env old mode fuel decl rawp q out result.
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some rawp.
Variable prior:SourceSignedFoundation.State C M H env old.
Local Definition old_installed:=SourceFoundation.semantic C M H env old
  (SourceStoredFoundation.foundation C M H env old(SourceSignedFoundation.stored C M H env old prior)).
Hypothesis verified:verifiedChecks mode=true.
Local Definition accepted:=NestedConstructorConstruction.accepted_run C M H env old mode fuel decl rawp q out result.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Local Definition current phi:=NestedConstructorConstruction.first_calls C M H env old mode fuel decl rawp q out result phi mode fuel verified.
Local Definition infer:=SourceServices.infer env1 first(CoreKnot.pureKnot mode fuel)current.
Local Definition sort:=SourceServices.sort env1 first(CoreKnot.pureKnot mode fuel)current.
Local Definition normal phi:=SourceKnot.whnf_sound env1 first phi(CoreKnot.pureKnot mode fuel)(current phi).
Local Definition equal:=SourceServices.defeq env1 first(CoreKnot.pureKnot mode fuel)current.
Local Definition calls0 phi:=SourceInstalledInvariant.core C M H env old old_installed phi fuel mode verified.
Local Definition types0 phi cv hc rho:=SourceServices.checked_type env old(CoreKnot.pureKnot mode fuel)calls0 cv hc phi rho.
Local Definition types1 phi cv hc rho:=SourceDeclaration.closed_type_sound env1 first ops
  (fun ph=>infer ph 0)(fun ph=>sort ph 0)cv hc phi rho.
Lemma unique:NoDup(ctxNames ctx).
Proof. eapply NestedFinalReadings.names_unique with(decl:=decl);eassumption. Qed.
Theorem future:forall next(model:EnvModel next),
  SourceModelExtension.Holds out(em_cval final)next(em_cval model)->
  forall T former caps c ctor np nf,
  Env_find env1 T=Some(CIInd former caps)->In T(ctxNames ctx)->Env_find out c=Some(CICtor ctor np nf)->
  caps_eta caps=true->caps_etaCtor caps=c->cv_lparams ctor=cv_lparams former->
  forall phi us ps major,
  length us=length(cv_lparams ctor)->length ps=caps_etaParams caps->
  IsTy(SpineModel.apps(SourceProjectionTypes.head(em_cval model)next phi T us)ps)->
  major ∈ˢ SpineModel.apps(SourceProjectionTypes.head(em_cval model)next phi T us)ps->major<>pt->
  let fields:=map(fun i=>field(S i)major)(seq 0(caps_etaFields caps))in
  SpineModel.Slots(SourceProjectionTypes.head(em_cval model)next phi c us)(ps++fields) /\
  SpineModel.apps(SourceProjectionTypes.head(em_cval model)next phi c us)(ps++fields)=major.
Proof.
  intros next model extension T former caps c ctor np nf hT hin hc heta he hl phi us ps major hu hps ht hm hn fields.
  pose proof(SourceModelExtension.lookup _ _ _ _
    (NestedFinalReadings.first_extension C M H env old mode fuel decl rawp q out result final final_growth)_ _ hT)as hTfinal.
  pose proof(SourceProjectionInvariant.head out(em_cval final)next(em_cval model)extension T(CIInd former caps)hTfinal phi us)as hformer.
  pose proof(SourceProjectionInvariant.head out(em_cval final)next(em_cval model)extension c(CICtor ctor np nf)hc phi us)as hctor.
  rewrite hformer in ht,hm;rewrite hctor.
  exact(NestedEtaFabrication.reconstructed C M H env old mode fuel sourceNp decl rawp q out result final final_growth shape
    prior verified OccChoice TupleExt TreeMeta T former caps c ctor np nf
    hT hin hc heta he hl phi us ps major hu hps ht hm hn).
Qed.
Theorem reduction:forall next(model:EnvModel next),
  SourceModelExtension.Holds out(em_cval final)next(em_cval model)->
  forall T former caps c ctor np nf,
  Env_find env1 T=Some(CIInd former caps)->In T(ctxNames ctx)->Env_find out c=Some(CICtor ctor np nf)->
  caps_eta caps=true->caps_etaCtor caps=c->cv_lparams ctor=cv_lparams former->
  forall phi runmode runfuel,
  (forall d e ty,CoreReduction.inferIO(CoreKnot.pureKnot runmode runfuel)next d e=ret ty->SourceClaims.IO next model phi d e ty)->
  (forall d e nf,CoreReduction.whnf(CoreKnot.pureKnot runmode runfuel)next d e=ret nf->SourceClaims.Red next model phi d e nf)->
  forall d major tm tmaj us,
  CoreReduction.inferIO(CoreKnot.pureKnot runmode runfuel)next d major=ret tm->
  CoreReduction.whnf(CoreKnot.pureKnot runmode runfuel)next d tm=ret tmaj->getAppFn tmaj=EConst T us->
  length(getAppArgs tmaj)=caps_etaParams caps->length us=length(cv_lparams former)->
  MajorPreparation.towerSlotsAll next T(caps_etaFields caps)=true->
  let fab:=mkAppN(EConst c us)(MajorPreparation.etaFabArgs T(getAppArgs tmaj)major(caps_etaFields caps))in
  MajorPreparation.scopeAllowed d fab major=true->SourceClaims.Red next model phi d major fab.
Proof.
  intros next model extension T former caps c ctor np nf hT hin hc heta he hl phi runmode runfuel io norm
    d major tm tmaj us hi hn hh hp hu hslots fab hscope.
  eapply SourceEtaFabrication.reduction with(former:=former)(ctor:=ctor)(np:=np)(nf:=nf)(tm:=tm)(tmaj:=tmaj);
    try eassumption.
  - exact(SourceModelExtension.lookup _ _ _ _ extension _ _ hc).
  - intros levels ps x hlevels hparams hty hx hne.
    exact(future next model extension T former caps c ctor np nf hT hin hc heta he hl phi levels ps x hlevels hparams hty hx hne).
Qed.
End Eta.
End NestedEtaPreparation.
Print Assumptions NestedEtaPreparation.reduction.
