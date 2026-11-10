(** Deferred phase-A guards already establish stored syntax scopes.
    The theorem proof itself is not stored, so its postponed guards are
    not needed to maintain the environment backing before phase B. *)
From Stdlib Require Import Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax BlockInstall SourceConstants SourceScopes SourceCheckerSplit SourceDeferredReassembly
  SourceOrdinaryShape SourceStaticClosure SourceEnvironmentPrefix CachedBlockStatic FlatConstructorInstall.
Unset Implicit Arguments.
Module SourceDeferredStatic.
Import BlockInstallation.
Module S:=SourceCheckerSplit.
Lemma header:forall env cv,S.installHeader env cv=ret tt->SourceConstants.ClosedWithParams(cv_lparams cv)(cv_type cv).
Proof.
  intros env cv hr;unfold S.installHeader in hr.
  do 3(apply bind_ok in hr as[[][_ hr]]).
  apply bind_ok in hr as[[][hb hr]];apply bind_ok in hr as[[][hf hr]];apply bind_ok in hr as[[][hu hr]].
  apply guard_ok in hb as[hb _];apply guard_ok in hf as[hf _];apply guard_ok in hu as[hu _].
  apply negb_true_iff in hf;split;[exact hu|split;[exact hf|]].
  pose proof(FlatConstructorInstallation.bvarBound_guard _ _ hb);lia.
Qed.
Lemma value:forall env cv val,S.installValueGuards env cv val=ret tt->SourceConstants.ClosedWithParams(cv_lparams cv)val.
Proof.
  intros env cv val hr;unfold S.installValueGuards in hr.
  apply bind_ok in hr as[[][hb hr]];apply bind_ok in hr as[[][hf hr]];apply bind_ok in hr as[[][hu hr]].
  apply guard_ok in hb as[hb _];apply guard_ok in hf as[hf _];apply guard_ok in hu as[hu _].
  apply negb_true_iff in hf;split;[exact hu|split;[exact hf|]].
  pose proof(FlatConstructorInstallation.bvarBound_guard _ _ hb);lia.
Qed.
Theorem info:forall env g hint,S.installHeader env(S.header g)=ret tt->
  (S.kind g<>S.TheoremValue->S.installValueGuards env(S.header g)(S.value g)=ret tt)->
  SourceScopes.ConstantScoped(SourceDeferredReassembly.info g hint).
Proof.
  intros env[k cv val]hint hh hv;destruct k;cbn[S.header S.kind S.value SourceDeferredReassembly.info]in *;split;
    try exact(header env cv hh);intros v he;try discriminate.
  inversion he;subst v;apply(value env cv val);apply hv;discriminate.
Qed.
Theorem installed:forall env g hint,CachedBlockStatic.Holds env->S.installHeader env(S.header g)=ret tt->
  (S.kind g<>S.TheoremValue->S.installValueGuards env(S.header g)(S.value g)=ret tt)->
  CachedBlockStatic.Holds(mkEnv(SourceDeferredReassembly.info g hint::env_consts env)(env_tables env)).
Proof.
  intros;apply SourceStaticClosure.ordinary;[exact H|unfold SourceDeferredReassembly.info;destruct(S.kind g);reflexivity|eapply info;eassumption].
Qed.
Lemma name:forall g hint,ci_name(SourceDeferredReassembly.info g hint)=cv_name(S.header g).
Proof. intros;unfold SourceDeferredReassembly.info;destruct(S.kind g);reflexivity. Qed.
End SourceDeferredStatic.
Print Assumptions SourceDeferredStatic.installed.
