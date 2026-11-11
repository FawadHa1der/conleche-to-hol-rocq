(** Exact K/eta/And major preparation with a constructed eta builder.
    K and And consume the actual hereditary proof-point certificates;
    eta consumes graded constructor reconstruction. Normalization and
    literal conversion follow the source order. The builder is a static
    value property supplied by the accepted own-family model. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall IotaExecution MajorPreparation
  CoreReduction CoreKnot CoreLiterals SourceClaims SourceReduction SourceMajorPoint SourceMajorPreparation
  SourceEtaFabrication SourceProjectionTypes SpineModel.
Import ListNotations.
Unset Implicit Arguments.
Module SourceMajorEtaPreparation.
Import BlockInstallation IotaExecution MajorPreparation CoreReduction CoreKnot CoreLiterals.
Section Preparation.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(coreMode:CheckMode)(limit:nat)(rules:list RecRule).
Local Abbreviation cval:=(em_cval model).
Hypothesis io:forall fuel d e ty,fuel<=limit->inferIO(pureKnot coreMode fuel)env d e=ret ty->SourceClaims.IO env model phi d e ty.
Hypothesis normal:forall fuel d e nf,fuel<=limit->whnf(pureKnot coreMode fuel)env d e=ret nf->SourceClaims.Red env model phi d e nf.
Hypothesis eta:forall rule ctor np nf T levels former caps,
  In rule rules->rr_eta rule=true->Env_find env(rr_ctor rule)=Some(CICtor ctor np nf)->
  getAppFn(IotaExecution.piResult(cv_type ctor))=EConst T levels->Env_find env T=Some(CIInd former caps)->
  cv_lparams ctor=cv_lparams former /\caps_etaCtor caps=rr_ctor rule /\
  forall us ps major,length us=length(cv_lparams ctor)->length ps=caps_etaParams caps->
  IsTy(SpineModel.apps(SourceProjectionTypes.head cval env phi T us)ps)->
  major ∈ˢ SpineModel.apps(SourceProjectionTypes.head cval env phi T us)ps->major<>pt->
  let xs:=map(fun i=>field(S i)major)(seq 0(caps_etaFields caps))in
  SpineModel.Slots(SourceProjectionTypes.head cval env phi(caps_etaCtor caps)us)(ps++xs) /\
  SpineModel.apps(SourceProjectionTypes.head cval env phi(caps_etaCtor caps)us)(ps++xs)=major.
Theorem convert:forall fuel mode d recName major out,fuel<=limit->verifiedChecks mode=true->
  majorToCtor mode(majorCalls(pureKnot coreMode fuel))env d recName rules major=ret out->
  SourceClaims.Red env model phi d major out.
Proof.
  intros fuel mode d recName major out hlim hv hr;unfold majorToCtor in hr.
  destruct(isCtorApp env major);[inversion hr;apply SourceReduction.refl|].
  destruct rules as[|rule rest];[inversion hr;apply SourceReduction.refl|].
  destruct rest;[|inversion hr;apply SourceReduction.refl].
  destruct(Env_find env(rr_ctor rule))as[ci|]eqn:hc;[|inversion hr;apply SourceReduction.refl].
  destruct ci as[a|a v h|a|a cp|ctor np nf|a mi rp rs];try(inversion hr;apply SourceReduction.refl).
  destruct(getAppFn(IotaExecution.piResult(cv_type ctor)))as[i|i ty|u|T levels|f a|A b|A b|A v b|lit|sn i e]eqn:hh;
    try(inversion hr;apply SourceReduction.refl).
  destruct(Env_find env T)as[ci|]eqn:hT;[|inversion hr;apply SourceReduction.refl].
  destruct ci as[a|a v h|a|former caps|a p n|a mi rp rs];try(inversion hr;apply SourceReduction.refl).
  destruct(rr_k rule)eqn:hk.
  - apply bind_ok in hr as[tm[hi hr]];apply bind_ok in hr as[tmaj[hn hr]].
    destruct(getAppFn tmaj);try(inversion hr;apply SourceReduction.refl).
    destruct(Name_eqb n T&&(length(cv_lparams ctor)=?length l));[|inversion hr;apply SourceReduction.refl].
    destruct(np<=?length(getAppArgs tmaj));[|inversion hr;apply SourceReduction.refl].
    exact(SourceMajorPoint.fabrication env model phi coreMode limit io normal fuel mode d tmaj major _ out hlim hv hr).
  - destruct(rr_eta rule)eqn:heta.
    + apply bind_ok in hr as[tm[hi hr]];apply bind_ok in hr as[tmaj[hn hr]].
      destruct(getAppFn tmaj)as[i|i ty|u|T' us|f a|A b|A b|A v b|lit|sn i e]eqn:ht;
        try(inversion hr;apply SourceReduction.refl).
      match type of hr with context[if ?guard then _ else _]=>destruct guard eqn:hguard end;
        [|inversion hr;apply SourceReduction.refl].
      destruct(scopeAllowed d(mkAppN(EConst(caps_etaCtor caps)us)
        (etaFabArgs T(getAppArgs tmaj)major(caps_etaFields caps)))major)eqn:hscope;
        [inversion hr;subst out|inversion hr;apply SourceReduction.refl].
      repeat rewrite andb_true_iff in hguard.
      assert(hsame:Name_eqb T' T=true)by tauto;apply Name_eqb_eq in hsame;subst T'.
      assert(hparams:length(getAppArgs tmaj)=caps_etaParams caps)by(apply Nat.eqb_eq;tauto).
      assert(hus:length us=length(cv_lparams former))by(apply Nat.eqb_eq;tauto).
      assert(htables:towerSlotsAll env T(caps_etaFields caps)=true)by tauto.
      destruct(eta rule ctor np nf T levels former caps(or_introl eq_refl)heta hc hh hT)as[hl[he build]].
      eapply SourceEtaFabrication.reduction with(former:=former)(ctor:=ctor)(np:=np)(nf:=nf)(tm:=tm)(tmaj:=tmaj)
        (mode:=coreMode)(fuel:=fuel);try eassumption.
      * intros;apply(io fuel);assumption.
      * intros;apply(normal fuel);assumption.
      * rewrite he;exact hc.
    + destruct(Name_eqb T andName);[|inversion hr;apply SourceReduction.refl].
      apply bind_ok in hr as[tm[hi hr]];apply bind_ok in hr as[tmaj[hn hr]].
      destruct(getAppFn tmaj);try(inversion hr;apply SourceReduction.refl).
      destruct(Name_eqb n T&&(length(getAppArgs tmaj)=?np)&&
        (length(cv_lparams ctor)=?length l)&&andRescueSlots env(rr_ctor rule)np l);
        [|inversion hr;apply SourceReduction.refl].
      exact(SourceMajorPoint.fabrication env model phi coreMode limit io normal fuel mode d tmaj major _ out hlim hv hr).
Qed.
Theorem prepared:forall fuel mode d recName major out,fuel<=limit->verifiedChecks mode=true->
  prepareMajor mode(majorCalls(pureKnot coreMode fuel))env d recName rules major=ret out->
  SourceClaims.Red env model phi d major out.
Proof.
  intros fuel mode d recName major out hlim hv hr;unfold prepareMajor in hr;destruct(recRuleK rules).
  - apply bind_ok in hr as[k[hk hr]];destruct(isCtorApp env k).
    + eapply SourceReduction.trans;[exact(convert fuel mode d recName major k hlim hv hk)|].
      eapply SourceMajorPreparation.literal;[|exact hr];intros a b h;exact(normal fuel d a b hlim h).
    + inversion hr;subst out;exact(convert fuel mode d recName major k hlim hv hk).
  - apply bind_ok in hr as[e[he hr]].
    assert(hred:SourceClaims.Red env model phi d major e).
    { destruct(isStrLit major);[inversion he;apply SourceReduction.refl|exact(convert fuel mode d recName major e hlim hv he)]. }
    destruct(isCtorApp env e);[inversion hr;subst out;exact hred|].
    apply bind_ok in hr as[e0[h0 hr]];apply bind_ok in hr as[e1[h1 hr]].
    eapply SourceReduction.trans;[exact hred|].
    eapply SourceReduction.trans;[exact(normal fuel d e e0 hlim h0)|].
    eapply SourceReduction.trans;[|exact(convert fuel mode d recName e1 out hlim hv hr)].
    eapply SourceMajorPreparation.literal;[|exact h1];intros a b h;exact(normal fuel d a b hlim h).
Qed.
End Preparation.
End SourceMajorEtaPreparation.
Print Assumptions SourceMajorEtaPreparation.prepared.
