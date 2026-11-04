(** The actual complete source dispatcher, restricted here by a theorem
    premise to the branches whose installed models have been constructed.
    No branch is changed or disabled in the executable checker. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics EnvExtend
  BlockInstall CoreReduction CoreKnot SourceKnot SourceValues SourceCanon SourcePins
  SourceBasisStage SourcePartialInvariant SourceInductiveStage SourceCheckDecl.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBasicAcceptance.
Import BlockInstallation CoreReduction CoreKnot.
Definition Basic d:Prop:=match d with
  | DeclAxiom cv=>cv_name cv=quotSoundName \/cv_name cv=sorryAxName
  | DeclInd block _=>exists kind,SourcePins.basisPinHit block=Some kind
  | _=>True end.
Section Model.
Context {V : Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable(fuel:nat)(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Let ops:=checkerOps(pureKnot mode fuel).
Hypothesis verified:verifiedChecks mode=true.
Theorem step : forall env(m:EnvModel env),SourcePartialInvariant.Holds C M H env m ->forall d out,
  Basic d ->SourceCheckDecl.check mode ops pins env d=ret out ->
  exists outModel:EnvModel out,SourcePartialInvariant.Holds C M H out outModel.
Proof.
  intros env m hm d out hb hr;destruct d as[cv|cv value hint|cv value|cv value|kind|block np|k cv].
  - destruct hb as[hn|hn].
    + cbn[SourceCheckDecl.check]in hr;unfold SourceCheckDecl.axiom in hr;rewrite hn,Name_eqb_refl in hr.
      unfold SourceInductiveStage.quotientSound in hr;destruct(SourceCanon.infoEqFast _ _)in hr;[|discriminate].
      inversion hr;subst out;exists m;exact hm.
    + destruct(SourceCheckDecl.skipped_sorry mode ops pins env cv out hn hr)as[-> hc];exists m;exact hm.
  - destruct(SourcePartialInvariant.definition C M H env m hm fuel mode pins cv value hint out verified hr)
      as[outModel hout];exists outModel;exact hout.
  - destruct(SourceCheckDecl.theorem_run mode ops pins env cv value out hr)as[hc hh].
    destruct(SourceValues.theorem_run ops env cv value out hh)as[hv[-> rest]].
    destruct(SourcePartialInvariant.other_value C M H env m hm fuel mode cv value(CIThm cv)
      verified eq_refl eq_refl eq_refl hc hv)as[outModel hout];exists outModel;exact hout.
  - destruct(SourceCheckDecl.opaque_run mode ops pins env cv value out hr)as[hc[hh rest]].
    destruct(SourceValues.opaque_run ops env cv value out hh)as[hv ->].
    destruct(SourcePartialInvariant.other_value C M H env m hm fuel mode cv value(CIAxiom cv)
      verified eq_refl eq_refl eq_refl hc hv)as[outModel hout];exists outModel;exact hout.
  - destruct(SourcePartialInvariant.basis C M H env m hm kind out hr)as[outModel hout];exists outModel;exact hout.
  - destruct hb as[kind hk].
    destruct(SourceInductiveStage.pinned_inductive_model C M H env m hm ops block np kind out hk hr)
      as[outModel hout];exists outModel;exact hout.
  - destruct(SourceInductiveStage.quotient_model C M H env m hm k cv out hr)as[outModel hout].
    exists outModel;exact hout.
Qed.
Theorem fold_model : forall ds env(m:EnvModel env)out,SourcePartialInvariant.Holds C M H env m ->
  Forall Basic ds ->SourceCheckDecl.fold mode ops pins env ds=ret out ->
  exists outModel:EnvModel out,SourcePartialInvariant.Holds C M H out outModel.
Proof.
  induction ds as[|d ds ih];intros env m out hm hb hr.
  - inversion hr;subst out;exists m;exact hm.
  - inversion hb as[|x xs hbasic hrest];subst x xs.
    apply bind_ok in hr as[next[hcheck hfold]];destruct(step env m hm d next hbasic hcheck)as[mnext hmnext].
    exact(ih next mnext out hmnext hrest hfold).
Qed.
Theorem model : forall ds env,Forall Basic ds ->SourceCheckDecl.checkDeclsPure mode ops pins ds=ret env ->
  exists m:EnvModel env,SourcePartialInvariant.Holds C M H env m.
Proof.
  intros ds env hb hr;exact(fold_model ds Env_empty(@EnvModel_empty V ST)env
    (SourcePartialInvariant.empty C M H)hb hr).
Qed.
Theorem checker : forall ds env,Forall Basic ds ->SourceCheckDecl.checkDeclsPure mode ops pins ds=ret env ->
  exists m:EnvModel env,forall phi fuel' mode',verifiedChecks mode'=true ->SourceKnot.Sound env m phi(pureKnot mode' fuel').
Proof.
  intros ds env hb hr;destruct(model ds env hb hr)as[m hm];exists m.
  exact(SourcePartialInvariant.core C M H env m hm).
Qed.
Theorem no_false : forall ds env ci,Forall Basic ds ->SourceCheckDecl.checkDeclsPure mode ops pins ds=ret env ->
  In ci(env_consts env) ->cv_type(toConstantVal ci)=EConst falseName[] ->False.
Proof.
  intros ds env ci hb hr hi ht;destruct(model ds env hb hr)as[m hm].
  pose proof(@em_mem V ST env m ci hi(fun _=>0)(fun _=>empty))as[hw hmem].
  rewrite ht in hw,hmem;cbn[WellDenoted interp]in hw,hmem;destruct hw as[fc[hf hl]].
  rewrite hf in hmem;rewrite(@em_false_empty V ST env m fc _ hf)in hmem;exact(not_mem_empty hmem).
Qed.
End Model.
End SourceBasicAcceptance.
Print Assumptions SourceBasicAcceptance.model.
Print Assumptions SourceBasicAcceptance.no_false.
