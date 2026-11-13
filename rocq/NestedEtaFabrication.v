(** Graded eta reconstruction for the actual nested constructor construction
    in any final table model retaining its assigned constructor values. *)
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
Import ListNotations.
Unset Implicit Arguments.
Module NestedEtaFabrication.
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
Theorem reconstructed:forall T former caps c ctor np nf,
  Env_find env1 T=Some(CIInd former caps)->In T(ctxNames ctx)->Env_find out c=Some(CICtor ctor np nf)->
  caps_eta caps=true->caps_etaCtor caps=c->cv_lparams ctor=cv_lparams former->
  forall phi us ps major,
  length us=length(cv_lparams ctor)->length ps=caps_etaParams caps->
  IsTy(SpineModel.apps(SourceProjectionTypes.head(em_cval final)out phi T us)ps)->
  major ∈ˢ SpineModel.apps(SourceProjectionTypes.head(em_cval final)out phi T us)ps->major<>pt->
  let fields:=map(fun i=>field(S i)major)(seq 0(caps_etaFields caps))in
  SpineModel.Slots(SourceProjectionTypes.head(em_cval final)out phi c us)(ps++fields) /\
  SpineModel.apps(SourceProjectionTypes.head(em_cval final)out phi c us)(ps++fields)=major.
Proof.
  intros T former caps c ctor np nf hT hin hc heta hcname hl phi us ps major hu hps hty hmem hmajorNe fields.
  destruct(SourceEtaRows.member ops env env1 rawp p isRec cvs ctx holes ctors sortss block_run context_run unique groups_run
    T former caps hT hin heta)as[m[ms[ctor0[nf0[sorts[hname[hcv[hms[hz[hcs[hidx[hctor[hpar hnf]]]]]]]]]]]]].
  destruct(NestedConstructorConstruction.constructor_values C M H env old mode fuel decl rawp q out result m[(ctor0,nf0)]hcs 0 ctor0 nf0 eq_refl)
    as[hlookup assigned].
  pose proof(SourceModelExtension.lookup _ _ _ _
    final_growth _ _ hlookup)as hfinal.
  rewrite <-hctor,hcname,hc in hfinal;inversion hfinal;subst ctor0 np nf0.
  destruct hnf as[hnf hcheck].
  assert(cname:c=cv_name ctor)by congruence.
  assert(hm:m<k)by(apply nth_error_Some;rewrite hname;discriminate).
  assert(hinCtor:In(ctor,nf)(concat ctors)).
  { apply in_concat;exists[(ctor,nf)];split;[exact(nth_error_In _ _ hcs)|left;reflexivity]. }
  assert(hlevels:cv_lparams ctor=ctxLps ctx).
  { eapply NestedFinalReadings.levels with(sourceNp:=sourceNp)(decl:=decl);eassumption. }
  rewrite hlevels in hu;rewrite hpar in hps.
  assert(hids:ids m=[]).
  { cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV hcv);exact hidx. }
  set(psi:=UniverseCompare.substFn phi(ctxLps ctx)us).
  destruct(NestedStructurePayload.presentation C M H env old mode fuel sourceNp decl rawp q out result final final_growth shape
    prior verified OccChoice TupleExt TreeMeta m T former ctor nf sorts hname hcv hcs hids hcheck
    phi us ps major hu hps hty hmem)as[payload[rawbody[rawfields[leaf[hfit[retained[hrawps[hrawfields[hrawfit hinject]]]]]]]]].
  assert(hpayload:length payload=nf).
  { pose proof(ConstructorReturnReading.spineFit_length V ST cval env1 psi _ _ _ hrawfit)as he.
    rewrite(proj1(InductiveBlocks.stripPis_rebuild _ _ _ _ hrawfields))in he;exact he. }
  assert(hfields:fields=payload).
  { unfold fields;rewrite hnf,<-hpayload,hinject.
    apply SourceStructureReconstruction.fields;rewrite <-hinject;exact hmajorNe. }
  pose proof(proj1(proj2(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcheck)))as hchecked.
  pose proof(proj1(types1 psi ctor hchecked base))as hwd.
  pose proof(proj1(SourceDeclaration.checked_scope _ _ _ hchecked))as defined.
  set(rest:=interp cval env1 psi(HoleMonotonicity.consList payload(HoleMonotonicity.consList ps base))leaf).
  assert(tele:SpineModel.TeleFit cval env1 psi base(cv_type ctor)(ps++payload)rest).
  { refine(SourceTelescopeExtension.prefix cval env1 psi(ctxNumParams ctx)(cv_type ctor)_ rawbody hrawps base ps payload rest hfit _).
    exact(FittedParameterEquality.fit_telescope cval env1 psi nf rawbody rawfields leaf hrawfields _ payload hrawfit). }
  assert(rebuilt:SpineModel.Slots(SourceProjectionTypes.head(em_cval final)out phi c us)(ps++payload)).
  { eapply SourceTelescopeExtension.instance with(env:=env1)(cval:=cval)(model:=final)
      (ci:=CICtor ctor(ctxNumParams ctx)nf)(rho:=base)(rest:=rest).
    - exact(NestedFinalReadings.first_extension C M H env old mode fuel decl rawp q out result final final_growth).
    - exact hc.
    - exact defined.
    - cbn[toConstantVal];rewrite hlevels;exact hu.
    - cbn[toConstantVal];rewrite hlevels;exact hwd.
    - cbn[toConstantVal];rewrite hlevels;exact tele. }
  assert(hread:SourceProjectionTypes.head(em_cval final)out phi c us=
    CurriedConstructorInstallation.curried C M H cval env1 psi ctx(w psi)(u psi)ids data base
      (FormerCheckFacts.parameters(ctxNumParams ctx)ctor)m 0).
  { rewrite cname;eapply NestedConstructorReading.head with(sourceNp:=sourceNp)(decl:=decl)(cs:=[(ctor,nf)])(nf:=nf);
      first[eassumption|reflexivity]. }
  rewrite hfields;split;[exact rebuilt|].
  rewrite hread,hinject;exact(SourceStructureReconstruction.application C M H cval env1 psi ctx(w psi)(u psi)ids data base
    (FormerCheckFacts.parameters(ctxNumParams ctx)ctor)m 0 ps payload hfit retained).
Qed.
End Eta.
End NestedEtaFabrication.
Print Assumptions NestedEtaFabrication.reconstructed.
