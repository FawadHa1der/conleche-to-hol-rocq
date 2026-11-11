(** Actual accepted structure models satisfy the installed eta value law.
    Constructor metadata, payload fitting, grading and reconstruction are
    derived from executed source checks and the constructed assignments. *)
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
Module NestedBlockEta.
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
Theorem new_entry:forall T former caps c ctor np nf,
  Env_find env1 T=Some(CIInd former caps)->In T(ctxNames ctx)->Env_find out c=Some(CICtor ctor np nf)->
  caps_eta caps=true->caps_etaCtor caps=c->cv_lparams ctor=cv_lparams former->
  forall phi us vs args ps major,
  length us=length(cv_lparams ctor)->length vs=length(cv_lparams former)->
  UniverseCompare.isEquivList us vs=Some true->length args=np+nf->length ps=caps_etaParams caps->
  SpineModel.Slots(SourceProjectionTypes.head(em_cval final)out phi c us)args->
  IsTy(SpineModel.apps(SourceProjectionTypes.head(em_cval final)out phi T vs)ps)->
  major ∈ˢ SpineModel.apps(SourceProjectionTypes.head(em_cval final)out phi T vs)ps->
  SpineModel.apps(SourceProjectionTypes.head(em_cval final)out phi c us)args<>pt->major<>pt->
  Forall2 SourceComparisonValues.WeakEq(firstn(caps_etaParams caps)args)ps->
  Forall2 SourceComparisonValues.WeakEq(skipn(caps_etaParams caps)args)
    (map(fun i=>field(S i)major)(seq 0(caps_etaFields caps)))->
  SpineModel.apps(SourceProjectionTypes.head(em_cval final)out phi c us)args=major.
Proof.
  intros T former caps c ctor np nf hT hin hc heta hcname hl phi us vs args ps major hu hv heq hargs hps slots hty hmem hne hmajorNe hparams hfields.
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
  rewrite <-hl,hlevels in hv;rewrite hpar in hps,hparams,hfields;rewrite hnf in hfields.
  assert(hids:ids m=[]).
  { cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV hcv);exact hidx. }
  pose proof(NullaryValueEta.head_levels out final c(CICtor ctor(ctxNumParams ctx)nf)hc phi us vs heq)as head_levels.
  pose proof(eq_ind _ (fun f=>SpineModel.Slots f args)slots _ head_levels)as slotsVs.
  pose proof(eq_ind _ (fun f=>SpineModel.apps f args<>pt)hne _ head_levels)as nonpointVs.
  clear slots hne;rename slotsVs into slots;rename nonpointVs into hne.
  refine(eq_trans(f_equal(fun f=>SpineModel.apps f args)head_levels)_).
  set(psi:=UniverseCompare.substFn phi(ctxLps ctx)vs).
  destruct(NestedStructurePayload.presentation C M H env old mode fuel sourceNp decl rawp q out result final final_growth shape
    prior verified OccChoice TupleExt TreeMeta m T former ctor nf sorts hname hcv hcs hids hcheck
    phi vs ps major hv hps hty hmem)as[payload[rawbody[rawfields[leaf[hfit[retained[hrawps[hrawfields[hrawfit hinject]]]]]]]]].
  assert(hpayload:length payload=nf).
  { pose proof(ConstructorReturnReading.spineFit_length V ST cval env1 psi _ _ _ hrawfit)as he.
    rewrite(proj1(InductiveBlocks.stripPis_rebuild _ _ _ _ hrawfields))in he;exact he. }
  pose proof(proj1(proj2(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcheck)))as hchecked.
  pose proof(proj1(types1 psi ctor hchecked base))as hwd.
  pose proof(proj1(SourceDeclaration.checked_scope _ _ _ hchecked))as defined.
  set(rest:=interp cval env1 psi(HoleMonotonicity.consList payload(HoleMonotonicity.consList ps base))leaf).
  assert(tele:SpineModel.TeleFit cval env1 psi base(cv_type ctor)(ps++payload)rest).
  { refine(SourceTelescopeExtension.prefix cval env1 psi(ctxNumParams ctx)(cv_type ctor)_ rawbody hrawps base ps payload rest hfit _).
    exact(FittedParameterEquality.fit_telescope cval env1 psi nf rawbody rawfields leaf hrawfields _ payload hrawfit). }
  assert(reconstructed:SpineModel.Slots(SourceProjectionTypes.head(em_cval final)out phi c vs)(ps++payload)).
  { eapply SourceTelescopeExtension.instance with(env:=env1)(cval:=cval)(model:=final)
      (ci:=CICtor ctor(ctxNumParams ctx)nf)(rho:=base)(rest:=rest).
    - exact(NestedFinalReadings.first_extension C M H env old mode fuel decl rawp q out result final final_growth).
    - exact hc.
    - exact defined.
    - cbn[toConstantVal];rewrite hlevels;exact hv.
    - cbn[toConstantVal];rewrite hlevels;exact hwd.
    - cbn[toConstantVal];rewrite hlevels;exact tele. }
  assert(hread:SourceProjectionTypes.head(em_cval final)out phi c vs=
    CurriedConstructorInstallation.curried C M H cval env1 psi ctx(w psi)(u psi)ids data base
      (FormerCheckFacts.parameters(ctxNumParams ctx)ctor)m 0).
  { rewrite cname;eapply NestedConstructorReading.head with(sourceNp:=sourceNp)(decl:=decl)(cs:=[(ctor,nf)])(nf:=nf);
      first[eassumption|reflexivity]. }
  exact(SourceStructureReconstruction.compared C M H cval env1 psi ctx(w psi)(u psi)ids data base
    (FormerCheckFacts.parameters(ctxNumParams ctx)ctor)m 0 _ args(ctxNumParams ctx)nf ps payload major
    hread hfit retained hpayload hinject slots reconstructed hne hmajorNe hparams hfields).
Qed.
Theorem installed:forall block,checkBlockTail ops block q=ret out->SourceEtaValues.Holds out(em_cval final).
Proof.
  intros block ht T former caps c ctor np nf hT hc heta hname hresT hresC hlevels
    phi us vs args ps major hu hv heq hx hp hcs hts hty hmem hne hmajor hparams hfields.
  assert(first_lookup:Env_find env1 T=Some(CIInd former caps)).
  { eapply NestedBlockEtaTargets.first_former;[exact ht|exact hT]. }
  destruct(in_dec Name_eq_dec T(ctxNames ctx))as[hin|hout].
  - exact(new_entry T former caps c ctor np nf first_lookup hin hc heta hname hlevels phi us vs args ps major
      hu hv heq hx hp hcs hty hmem hne hmajor hparams hfields).
  - rewrite(NestedBlockEtaTargets.old_former C M H env old mode fuel decl rawp q out result T hout)in first_lookup.
    pose proof(NestedConstructedFields.old_extension C M H env old mode fuel decl rawp q out result final final_growth)as ext.
    pose proof(SourceInstalledInvariant.data C M H env old old_installed)as old_data.
    destruct(SourceDataInvariant.eta_targets _ _ old_data T former caps first_lookup heta hresT)as[ctor0[np0[nf0 hc0]]];rewrite hname in hc0.
    pose proof(SourceModelExtension.lookup _ _ _ _ ext c _ hc0)as hret;rewrite hc in hret;inversion hret;subst ctor0 np0 nf0.
    rewrite(SourceProjectionInvariant.head _ _ _ _ ext c _ hc0)in hcs,hne|-*.
    rewrite(SourceProjectionInvariant.head _ _ _ _ ext T _ first_lookup)in hts,hty,hmem.
    exact(SourceDataInvariant.eta_values _ _ old_data T former caps c ctor np nf first_lookup hc0 heta hname hresT hresC hlevels
      phi us vs args ps major hu hv heq hx hp hcs hts hty hmem hne hmajor hparams hfields).
Qed.
End Eta.
End NestedBlockEta.
Print Assumptions NestedBlockEta.installed.
