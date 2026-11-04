(** The actual source fold starts from empty and now handles all compiler
    trust axioms with the identities established by earlier opaque checks.
    Standard axioms and general inductives remain the explicit scope gap. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics EnvExtend
  BlockInstall CoreReduction CoreKnot SourceKnot SourceValues SourceCanon SourcePins
  SourceTrustStage SourceInductiveStage SourceCheckDecl SourcePartialInvariant SourceReduceInvariant
  SourceTrackedBasis SourceTrackedValues SourceTrustedAxiom SourceFoldFalse SourcePrepareFront.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTrustedAcceptance.
Import BlockInstallation CoreReduction CoreKnot.
Definition Supported d:Prop:=match d with
  | DeclAxiom cv=>cv_name cv=quotSoundName \/cv_name cv=sorryAxName \/Name_mem(cv_name cv)SourceTrustedAxiom.Names=true
  | DeclInd block _=>exists kind,SourcePins.basisPinHit block=Some kind
  | _=>True end.
Section Model.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(fuel:nat)(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Let ops:=checkerOps(pureKnot mode fuel).
Hypothesis verified:verifiedChecks mode=true.
Theorem step : forall env(m:EnvModel env),SourcePartialInvariant.Holds C M H env m ->
  SourceReduceInvariant.Certified env m ->forall d out,
  Supported d ->SourceCheckDecl.check mode ops pins env d=ret out ->
  exists outModel:EnvModel out,SourcePartialInvariant.Holds C M H out outModel /\SourceReduceInvariant.Certified out outModel.
Proof.
  intros env m old cert d out hd hr;destruct d as[cv|cv value hint|cv value|cv value|kind|block np|k cv].
  - destruct hd as[hn|[hn|hn]].
    + cbn[SourceCheckDecl.check]in hr;unfold SourceCheckDecl.axiom in hr;rewrite hn,Name_eqb_refl in hr.
      unfold SourceInductiveStage.quotientSound in hr;destruct(SourceCanon.infoEqFast _ _)in hr;[|discriminate].
      inversion hr;subst out;exists m;auto.
    + destruct(SourceCheckDecl.skipped_sorry mode ops pins env cv out hn hr)as[-> hc];exists m;auto.
    + destruct(SourceTrustedAxiom.step C M H fuel mode env m cv out old cert verified hn hr)as[outModel[hm[hc hg]]].
      exists outModel;auto.
  - exact(SourceTrackedValues.definition C M H fuel mode verified env m old cert pins cv value hint out hr).
  - destruct(SourceCheckDecl.theorem_run mode ops pins env cv value out hr)as[hc hv].
    exact(SourceTrackedValues.theorem_value C M H fuel mode verified env m old cert cv value out hc hv).
  - exact(SourceTrackedValues.opaque C M H fuel mode verified env m old cert cv value out hr).
  - exact(SourceTrackedBasis.step C M H env m old cert kind out hr).
  - destruct hd as[kind hk];cbn[SourceCheckDecl.check]in hr;unfold SourceInductiveStage.inductive in hr;rewrite hk in hr.
    exact(SourceTrackedBasis.step C M H env m old cert kind out hr).
  - cbn[SourceCheckDecl.check]in hr;unfold SourceInductiveStage.quotient in hr.
    destruct(SourcePins.quotPinHit k cv);[|discriminate];destruct k.
    + exact(SourceTrackedBasis.step C M H env m old cert BasisQuot out hr).
    + inversion hr;subst out;exists m;auto.
    + inversion hr;subst out;exists m;auto.
    + inversion hr;subst out;exists m;auto.
    + inversion hr;subst out;exists m;auto.
Qed.
Theorem fold_model : forall ds env(m:EnvModel env)out,
  SourcePartialInvariant.Holds C M H env m ->SourceReduceInvariant.Certified env m ->
  Forall Supported ds ->SourceCheckDecl.fold mode ops pins env ds=ret out ->
  exists outModel:EnvModel out,SourcePartialInvariant.Holds C M H out outModel /\SourceReduceInvariant.Certified out outModel.
Proof.
  induction ds as[|d ds ih];intros env m out old cert hd hr.
  - inversion hr;subst out;exists m;auto.
  - inversion hd as[|x xs hd' hds];subst x xs;apply bind_ok in hr as[next[hcheck hfold]].
    destruct(step env m old cert d next hd' hcheck)as[mnext[hm hc]].
    exact(ih next mnext out hm hc hds hfold).
Qed.
Theorem model : forall ds env,Forall Supported ds ->SourceCheckDecl.checkDeclsPure mode ops pins ds=ret env ->
  exists m:EnvModel env,SourcePartialInvariant.Holds C M H env m /\SourceReduceInvariant.Certified env m.
Proof.
  intros ds env hd hr;exact(fold_model ds Env_empty(@EnvModel_empty V ST)env
    (SourcePartialInvariant.empty C M H)SourceReduceInvariant.empty hd hr).
Qed.
Theorem fold_no_false : forall ds env(m:EnvModel env)out,
  SourcePartialInvariant.Holds C M H env m ->SourceReduceInvariant.Certified env m ->
  Forall Supported ds ->SourceCheckDecl.fold mode ops pins env ds=ret out ->
  forall cv value,cv_type cv=EConst falseName[] ->~In(DeclThm cv value)ds.
Proof.
  induction ds as[|d ds ih];intros env m out old cert hd hr cv value ht hin;[contradiction|].
  inversion hd as[|x xs hd' hds];subst x xs;apply bind_ok in hr as[next[hcheck hfold]].
  destruct hin as[he|hin].
  - subst d;destruct(SourceCheckDecl.theorem_run mode ops pins env cv value next hcheck)as[hc hv].
    destruct(SourceValues.theorem_run ops env cv value next hv)as[hh rest].
    exact(SourceFoldFalse.value_impossible C M H fuel mode verified env m old cv value ht hc hh).
  - destruct(step env m old cert d next hd' hcheck)as[mnext[hm hcert]].
    exact(ih next mnext out hm hcert hds hfold cv value ht hin).
Qed.
Theorem rejected : forall ds cv value,Forall Supported ds ->In(DeclThm cv value)ds ->
  cv_type cv=EConst falseName[] ->exists error,SourceCheckDecl.checkDeclsPure mode ops pins ds=inl error.
Proof.
  intros ds cv value hd hin ht;destruct(SourceCheckDecl.checkDeclsPure mode ops pins ds)as[error|env]eqn:hr;
    [exists error;reflexivity|].
  exfalso;exact(fold_no_false ds Env_empty(@EnvModel_empty V ST)env(SourcePartialInvariant.empty C M H)
    SourceReduceInvariant.empty hd hr cv value ht hin).
Qed.
Theorem front_rejected : forall pre ds cv value,Forall Supported pre ->Forall Supported ds ->
  In(DeclThm cv value)ds ->cv_type cv=EConst falseName[] ->exists error,
  SourceCheckDecl.checkDeclsPure mode ops pins(fst(SourcePrepareFront.front pre ds)++snd(SourcePrepareFront.front pre ds))=inl error.
Proof.
  intros pre ds cv value hp hd hi ht;apply(rejected _ cv value).
  - exact(SourcePrepareFront.closed_property Supported pre ds hp hd).
  - exact(SourcePrepareFront.keeps pre ds(DeclThm cv value)hi).
  - exact ht.
Qed.
End Model.
End SourceTrustedAcceptance.
Print Assumptions SourceTrustedAcceptance.model.
Print Assumptions SourceTrustedAcceptance.front_rejected.
