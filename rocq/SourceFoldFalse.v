(** False theorem records cannot occur in an accepted actual source fold
    over the currently modelled basis/value branch family. The theorem
    reasons at the record's own prefix; no final lookup surrogate is used. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics EnvExtend
  BlockInstall CoreReduction CoreKnot SourceKnot SourceValues SourceServices
  NatWfChecks SourcePartialInvariant SourceCheckDecl SourceBasicAcceptance.
Import ListNotations.
Unset Implicit Arguments.
Module SourceFoldFalse.
Import BlockInstallation CoreReduction CoreKnot.
Section Proof.
Context {V : Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable(fuel:nat)(mode:CheckMode)(pins:list NatWfChecks.PinSet).
Let r:=pureKnot mode fuel.
Let ops:=checkerOps r.
Hypothesis verified:verifiedChecks mode=true.
Theorem value_impossible : forall env(m:EnvModel env),SourcePartialInvariant.Holds C M H env m ->
  forall cv value,cv_type cv=EConst falseName[] ->checkConstantVal ops env cv=ret tt ->
  SourceValues.checkValue ops env cv value=ret tt ->False.
Proof.
  intros env m hm cv value ht hc hv.
  set(calls:=fun phi=>SourcePartialInvariant.core C M H env m hm phi fuel mode verified).
  destruct(@SourceServices.checked_type V ST env m r calls cv hc(fun _=>0)(fun _=>empty))as[hw hty].
  pose proof(proj2(@SourceValues.value_typed V ST env m r calls cv value hc hv(fun _=>0)(fun _=>empty)))as hmem.
  rewrite ht in hw,hmem;cbn[WellDenoted interp]in hw,hmem;destruct hw as[fc[hf hl]].
  rewrite hf in hmem;rewrite(@em_false_empty V ST env m fc _ hf)in hmem;exact(not_mem_empty hmem).
Qed.
Theorem fold_no_false : forall ds env(m:EnvModel env)out,
  SourcePartialInvariant.Holds C M H env m ->Forall SourceBasicAcceptance.Basic ds ->
  SourceCheckDecl.fold mode ops pins env ds=ret out ->
  forall cv value,cv_type cv=EConst falseName[] ->~In(DeclThm cv value)ds.
Proof.
  induction ds as[|d ds ih];intros env m out hm hb hr cv value ht hin;[contradiction|].
  inversion hb as[|x xs hbasic hrest];subst x xs;apply bind_ok in hr as[next[hcheck hfold]].
  destruct hin as[he|hin].
  - subst d;destruct(SourceCheckDecl.theorem_run mode ops pins env cv value next hcheck)as[hc hh].
    destruct(SourceValues.theorem_run ops env cv value next hh)as[hv rest].
    exact(value_impossible env m hm cv value ht hc hv).
  - destruct(SourceBasicAcceptance.step C M H fuel mode pins verified env m hm d next hbasic hcheck)as[mnext hmnext].
    exact(ih next mnext out hmnext hrest hfold cv value ht hin).
Qed.
Theorem rejected : forall ds cv value,Forall SourceBasicAcceptance.Basic ds ->
  In(DeclThm cv value)ds ->cv_type cv=EConst falseName[] ->
  exists error,SourceCheckDecl.checkDeclsPure mode ops pins ds=inl error.
Proof.
  intros ds cv value hb hin ht;destruct(SourceCheckDecl.checkDeclsPure mode ops pins ds)as[error|env]eqn:hr;
    [exists error;reflexivity|].
  exfalso;exact(fold_no_false ds Env_empty(@EnvModel_empty V ST)env
    (SourcePartialInvariant.empty C M H)hb hr cv value ht hin).
Qed.
End Proof.
End SourceFoldFalse.
Print Assumptions SourceFoldFalse.rejected.
