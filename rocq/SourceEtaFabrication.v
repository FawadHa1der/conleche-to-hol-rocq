(** The actual eta-major branch is a source reduction once the accepted
    constructor supplies its graded reconstruction. The proof derives all
    syntax/context facts and argument denotation from the executed IO/whnf
    calls and actual projection tables. It never infers grading from eta
    equality alone. GeneralEtaFabrication constructs the value premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall OpenTyping
  MajorPreparation CoreReduction CoreKnot SourceFrame SourceContext SourceClaims SourceSpines
  SourceScopeAllowed SourceUnitCertificate SourceComparisonValues SourceProjectionTypes SpineModel.
Import ListNotations.
Unset Implicit Arguments.
Module SourceEtaFabrication.
Import BlockInstallation OpenTyping SourceFrame SourceContext CoreReduction CoreKnot.
Section Fabrication.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(mode:CheckMode)(fuel:nat).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation calls:=(pureKnot mode fuel).
Hypothesis io:forall d e T,inferIO calls env d e=ret T->SourceClaims.IO env model phi d e T.
Hypothesis normal:forall d e nf,whnf calls env d e=ret nf->SourceClaims.Red env model phi d e nf.
Variables(T:Name)(former:ConstantVal)(caps:IndCaps)(c:Name)(ctor:ConstantVal)(np nf:nat).
Hypothesis ctor_lookup:Env_find env c=Some(CICtor ctor np nf).
Hypothesis levels:cv_lparams ctor=cv_lparams former.
Hypothesis build:forall us ps major,length us=length(cv_lparams ctor)->length ps=caps_etaParams caps->
  IsTy(SpineModel.apps(SourceProjectionTypes.head cval env phi T us)ps)->
  major ∈ˢ SpineModel.apps(SourceProjectionTypes.head cval env phi T us)ps->major<>pt->
  let xs:=map(fun i=>field(S i)major)(seq 0(caps_etaFields caps))in
  SpineModel.Slots(SourceProjectionTypes.head cval env phi c us)(ps++xs) /\
  SpineModel.apps(SourceProjectionTypes.head cval env phi c us)(ps++xs)=major.
Theorem reduction:forall d major tm tmaj us,
  inferIO calls env d major=ret tm->whnf calls env d tm=ret tmaj->getAppFn tmaj=EConst T us->
  length(getAppArgs tmaj)=caps_etaParams caps->length us=length(cv_lparams former)->
  MajorPreparation.towerSlotsAll env T(caps_etaFields caps)=true->
  let fab:=mkAppN(EConst c us)(MajorPreparation.etaFabArgs T(getAppArgs tmaj)major(caps_etaFields caps))in
  MajorPreparation.scopeAllowed d fab major=true->SourceClaims.Red env model phi d major fab.
Proof.
  intros d major tm tmaj us hi hn hh hparams hu htables fab allowed hf.
  destruct(SourceScopeAllowed.frame d fab major allowed hf)as[hfab hsub].
  split;[exact hfab|split;[exact hsub|]].
  intros gamma rho hc hs hg hw hne.
  assert(hnot:forall A B,tmaj<>EForall A B)by(intros A B he;rewrite he in hh;discriminate).
  destruct(SourceUnitCertificate.io_normal_mem env model phi mode fuel io normal d major tm tmaj hi hn hnot hf)
    as[hft[hsubt hread]].
  destruct(hread gamma rho hc hs hg hw hne)as[hwt[ht hm]].
  pose proof(SourceComparisonValues.args env model phi d gamma rho tmaj
    (SourceComparisonValues.ready env model phi d gamma rho tmaj hft
      (ctx_sub cval env phi d gamma major tmaj hsubt hc)(leaves_gr_sub cval env phi d major tmaj rho hsubt hg)hwt))as hargs.
  pose proof(SourceComparisonValues.projections env model phi d gamma rho T major(caps_etaFields caps)
    (SourceComparisonValues.ready env model phi d gamma rho major hf hc hg hw)htables)as hprojs.
  assert(hreadt:interp cval env phi rho(readAt d tmaj)=
    SpineModel.apps(SourceProjectionTypes.head cval env phi T us)
      (map(fun a=>interp cval env phi rho(readAt d a))(getAppArgs tmaj))).
  { rewrite <-(mkAppN_getApp tmaj)at 1;rewrite SourceSpines.reading,hh,SpineModel.interp_apps,map_map;reflexivity. }
  assert(hctorus:length us=length(cv_lparams ctor))by(now rewrite levels).
  destruct(build us(map(fun a=>interp cval env phi rho(readAt d a))(getAppArgs tmaj))
    (interp cval env phi rho(readAt d major))hctorus ltac:(rewrite length_map;exact hparams)
    (eq_rect _ IsTy ht _ hreadt)(eq_rect _ (fun A=>interp cval env phi rho(readAt d major) ∈ˢ A)hm _ hreadt)hne)
    as[hslots hvalue].
  assert(hfabargs:Forall(fun a=>WellDenoted cval env phi rho(readAt d a))
    (MajorPreparation.etaFabArgs T(getAppArgs tmaj)major(caps_etaFields caps))).
  { unfold MajorPreparation.etaFabArgs;apply Forall_app;split;
      eapply Forall_impl;[|exact hargs| |exact hprojs];intros a h;exact(proj2 h). }
  assert(hvalues:map(fun a=>interp cval env phi rho(readAt d a))
    (MajorPreparation.etaFabArgs T(getAppArgs tmaj)major(caps_etaFields caps))=
    map(fun a=>interp cval env phi rho(readAt d a))(getAppArgs tmaj)++
    map(fun i=>field(S i)(interp cval env phi rho(readAt d major)))(seq 0(caps_etaFields caps))).
  { unfold MajorPreparation.etaFabArgs;rewrite map_app,SourceComparisonValues.projection_values;reflexivity. }
  split.
  - unfold fab;rewrite SourceSpines.reading.
    apply SpineModel.wellDenoted_spine_of_slots.
    + exists(CICtor ctor np nf);split;[exact ctor_lookup|exact hctorus].
    + rewrite Forall_map;exact hfabargs.
    + rewrite map_map;change(SpineModel.Slots(SourceProjectionTypes.head cval env phi c us)
        (map(fun a=>interp cval env phi rho(readAt d a))
          (MajorPreparation.etaFabArgs T(getAppArgs tmaj)major(caps_etaFields caps)))).
      exact(eq_ind _ (SpineModel.Slots(SourceProjectionTypes.head cval env phi c us))hslots _ (eq_sym hvalues)).
  - unfold fab;rewrite SourceSpines.reading,SpineModel.interp_apps,map_map.
    change(interp cval env phi rho(readAt d major)=SpineModel.apps(SourceProjectionTypes.head cval env phi c us)
      (map(fun a=>interp cval env phi rho(readAt d a))
        (MajorPreparation.etaFabArgs T(getAppArgs tmaj)major(caps_etaFields caps)))).
    rewrite hvalues;exact(eq_sym hvalue).
Qed.
End Fabrication.
End SourceEtaFabrication.
Print Assumptions SourceEtaFabrication.reduction.
