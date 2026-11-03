(** The definition stage through structural Nat certification, exactly
    before checkDecl's separate WF-operation pin gate. The accepted stage
    constructs its model and exports the PRE-insertion recurrence claims. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall
  CoreReduction CoreNative SourceClaims SourceKnot SourceServices SourceValues
  SourceScopes EnvironmentGrowth NatOperationChecks.
Unset Implicit Arguments.
Module NatOperationInstall.
Import BlockInstallation CoreReduction NatOperationChecks.
Definition definitionStage ops env cv value hint : Result Env :=
  checkConstantVal ops env cv ;;
  env2 <- SourceValues.checkDefnVal ops env cv value hint ;;
  checkStructural ops env env2 (cv_name cv) ;; ret env2.
Theorem stage_inv : forall ops env cv value hint env', definitionStage ops env cv value hint=ret env' ->
  checkConstantVal ops env cv=ret tt /\ SourceValues.checkDefnVal ops env cv value hint=ret env' /\
  checkStructural ops env env' (cv_name cv)=ret tt.
Proof.
  intros ops env cv value hint env' h; unfold definitionStage in h.
  apply bind_ok in h as [[] [hc h]]; apply bind_ok in h as [env2 [hv h]].
  apply bind_ok in h as [[] [hn h]]; inversion h; subst; auto.
Qed.
Section Installed.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (r : Calls).
Hypothesis calls : forall phi, SourceKnot.Sound env m phi r.
Let ops := checkerOps r.
Theorem recurrence_claims : forall phi equations,
  certifyNatEqs ops env equations=ret true ->
  Forall (fun ab=>SourceClaims.DefEq env m phi 2 (fst ab) (snd ab)) equations.
Proof.
  intros phi equations h; apply certify_inv in h.
  eapply Forall_impl; [|exact h]; intros [a b] he; exact (SourceServices.defeq env m r calls phi 2 a b he).
Qed.
Theorem structural_claims : forall phi env2 c,
  Name_mem c CoreNative.natOpNames=true -> checkStructural ops env env2 c=ret tt ->
  exists cv value hint, Env_find env2 c=Some (CIDefn cv value hint) /\
    Forall (fun ab=>SourceClaims.DefEq env m phi 2 (substConst0 c value (fst ab)) (substConst0 c value (snd ab))) (natOpEquations 0 c).
Proof.
  intros phi env2 c hc h; destruct (structural_inv ops env env2 c hc h) as [hg [hp [cv [value [hint [hf he]]]]]].
  exists cv,value,hint; split; [exact hf|].
  eapply Forall_impl; [|exact he]; intros [a b] heq; exact (SourceServices.defeq env m r calls phi 2 _ _ heq).
Qed.
Definition installed : forall cv value hint env',
  definitionStage ops env cv value hint=ret env' ->
  {out : EnvModel env' & EnvironmentGrowth.Grows env (em_cval m) env' (em_cval out) /\
    forall phi, em_cval out (cv_name cv) phi=SourceValues.valueReading env m value phi}.
Proof.
  intros cv value hint env' h; destruct (stage_inv ops env cv value hint env' h) as [hc [hv hn]].
  exact (SourceValues.defn_install env m r calls cv value hint env' hc hv).
Defined.
Theorem scoped : forall cv value hint env', SourceScopes.Scoped env ->
  definitionStage ops env cv value hint=ret env' -> SourceScopes.Scoped env'.
Proof.
  intros cv value hint env' hs h; destruct (stage_inv ops env cv value hint env' h) as [hc [hv hn]].
  exact (SourceScopes.defn ops env cv value hint env' hs hc hv).
Qed.
End Installed.
End NatOperationInstall.
Print Assumptions NatOperationInstall.installed.
Print Assumptions NatOperationInstall.structural_claims.
