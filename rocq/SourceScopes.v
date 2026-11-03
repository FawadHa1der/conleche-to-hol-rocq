(** The source declaration guards maintain precisely the parameter/closure
    facts consumed by source constant inference and delta unfolding. *)
From ConLeche Require Import Syntax Semantics EnvExtend BlockInstall
  SourceConstants SourceDeclaration SourceValues.
Unset Implicit Arguments.
Module SourceScopes.
Import BlockInstallation.
Definition ConstantScoped ci :=
  SourceConstants.ClosedWithParams (cv_lparams (toConstantVal ci)) (cv_type (toConstantVal ci)) /\
  forall v, const_value ci=Some v -> SourceConstants.ClosedWithParams (cv_lparams (toConstantVal ci)) v.
Definition Scoped env := forall c ci, Env_find env c=Some ci -> ConstantScoped ci.
Theorem empty : Scoped Env_empty.
Proof. intros c ci h; discriminate. Qed.
Theorem cons : forall env ci, Scoped env -> ConstantScoped ci ->
  Scoped (mkEnv (ci::env_consts env) (env_tables env)).
Proof.
  intros env ci hs hc c found hf.
  destruct (Env_find_prepend_inv env ci found c hf) as [[-> ->]|[hne hfind]]; [exact hc|exact (hs c found hfind)].
Qed.
Theorem checked : forall ops env cv value ci,
  toConstantVal ci=cv -> (forall v, const_value ci=Some v -> v=value) ->
  checkConstantVal ops env cv=ret tt -> SourceValues.checkValue ops env cv value=ret tt -> ConstantScoped ci.
Proof.
  intros ops env cv value ci hcv hc ht hv; unfold ConstantScoped; rewrite hcv; split.
  - exact (SourceDeclaration.checked_scope ops env cv ht).
  - intros v he; rewrite (hc v he); exact (SourceValues.value_scope ops env cv value hv).
Qed.
Theorem defn : forall ops env cv value hint env', Scoped env ->
  checkConstantVal ops env cv=ret tt -> SourceValues.checkDefnVal ops env cv value hint=ret env' -> Scoped env'.
Proof.
  intros ops env cv value hint env' hs ht hv; destruct (SourceValues.defn_run ops env cv value hint env' hv) as [hc ->].
  apply cons; [exact hs|eapply checked with (value:=value); [reflexivity|intros v h; inversion h; reflexivity|exact ht|exact hc]].
Qed.
Theorem opaque : forall ops env cv value env', Scoped env ->
  checkConstantVal ops env cv=ret tt -> SourceValues.checkOpaqueVal ops env cv value=ret env' -> Scoped env'.
Proof.
  intros ops env cv value env' hs ht hv; destruct (SourceValues.opaque_run ops env cv value env' hv) as [hc ->].
  apply cons; [exact hs|eapply checked with (value:=value); [reflexivity|intros v h; discriminate|exact ht|exact hc]].
Qed.
Theorem theorem : forall ops env cv value env', Scoped env ->
  checkConstantVal ops env cv=ret tt -> SourceValues.checkThmVal ops env cv value=ret env' -> Scoped env'.
Proof.
  intros ops env cv value env' hs ht hv; destruct (SourceValues.theorem_run ops env cv value env' hv) as [hc [-> rest]].
  apply cons; [exact hs|eapply checked with (value:=value); [reflexivity|intros v h; discriminate|exact ht|exact hc]].
Qed.
Theorem declaration_scope : forall env, Scoped env -> forall c ci, Env_find env c=Some ci ->
  SourceConstants.ClosedWithParams (cv_lparams (toConstantVal ci)) (cv_type (toConstantVal ci)).
Proof. intros env h c ci hf; exact (proj1 (h c ci hf)). Qed.
Theorem definition_scope : forall env, Scoped env -> forall c cv value hint, Env_find env c=Some (CIDefn cv value hint) ->
  SourceConstants.ClosedWithParams (cv_lparams cv) value.
Proof. intros env h c cv value hint hf; exact (proj2 (h c (CIDefn cv value hint) hf) value eq_refl). Qed.
End SourceScopes.
Print Assumptions SourceScopes.defn.
Print Assumptions SourceScopes.definition_scope.
