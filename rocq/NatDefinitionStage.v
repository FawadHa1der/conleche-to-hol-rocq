(** The complete source definition branch: ordinary type/value checks,
    structural certification, then the WF variant gate when applicable.
    The constructed model carries the proved structural invariant. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall
  CoreReduction CoreNative SourceKnot SourceValues SourceScopes EnvironmentGrowth
  NatOperationChecks NatWfChecks NatWfRunFacts NatOperationInstall NatEquationInstall NatEquationInvariant.
Import ListNotations.
Unset Implicit Arguments.
Module NatDefinitionStage.
Import BlockInstallation CoreReduction CoreNative NatOperationChecks NatWfChecks.
Definition check ops pins env cv value hint : Result Env :=
  env2<-NatOperationInstall.definitionStage ops env cv value hint;;
  (if Name_mem (cv_name cv) natOpWfNames then checkDivModPin ops pins env env2 (cv_name cv) else ret tt);;
  ret env2.
Theorem run : forall ops pins env cv value hint env', check ops pins env cv value hint=ret env' ->
  checkConstantVal ops env cv=ret tt /\ SourceValues.checkValue ops env cv value=ret tt /\
  env'=NatEquationInstall.outEnv env cv value hint /\
  checkStructural ops env env' (cv_name cv)=ret tt /\
  (Name_mem (cv_name cv) natOpWfNames=true -> checkDivModPin ops pins env env' (cv_name cv)=ret tt).
Proof.
  intros ops pins env cv value hint env' h; unfold check in h.
  apply bind_ok in h as [env2 [hstage h]]; apply bind_ok in h as [[] [hwf h]]; inversion h; subst env2.
  destruct (NatOperationInstall.stage_inv ops env cv value hint env' hstage) as [ht [hv hn]].
  destruct (SourceValues.defn_run ops env cv value hint env' hv) as [hval hout].
  split; [exact ht|split; [exact hval|split; [exact hout|split; [exact hn|]]]].
  intro hc; rewrite hc in hwf; exact hwf.
Qed.
Theorem wf_pins : forall ops pins env cv value hint env',
  check ops pins env cv value hint=ret env' -> Name_mem (cv_name cv) natOpWfNames=true ->
  natOpGuard env' (cv_name cv)=true /\ natOpStoredOk env' (cv_name cv)=true.
Proof.
  intros ops pins env cv value hint env' h hc.
  destruct (run ops pins env cv value hint env' h) as [_ [_ [_ [_ hw]]]].
  exact (NatWfRunFacts.native_pins ops pins env env' (cv_name cv) hc (hw hc)).
Qed.
Section Model.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (r : Calls).
Hypothesis calls : forall phi, SourceKnot.Sound env m phi r.
Definition install : forall pins cv value hint env',
  SourceScopes.Scoped env -> NatEquationInvariant.Certified env (em_cval m) ->
  check (checkerOps r) pins env cv value hint=ret env' ->
  {out : EnvModel env' & EnvironmentGrowth.Grows env (em_cval m) env' (em_cval out) /\
    SourceScopes.Scoped env' /\ NatEquationInvariant.Certified env' (em_cval out)}.
Proof.
  intros pins cv value hint env' hscope hcert h.
  destruct (run (checkerOps r) pins env cv value hint env' h) as [ht [hv [-> [hn hwf]]]].
  exists (NatEquationInstall.outModel env m r calls cv value hint ht hv); split.
  - exact (NatEquationInstall.growth env m r calls cv value hint ht hv).
  - split.
    + apply SourceScopes.cons; [exact hscope|].
      apply (SourceScopes.checked (checkerOps r) env cv value (CIDefn cv value hint));
        [reflexivity|intros v he; inversion he; reflexivity|exact ht|exact hv].
    + exact (NatEquationInvariant.definition env m r calls cv value hint ht hv hcert hn).
Defined.
End Model.
End NatDefinitionStage.
Print Assumptions NatDefinitionStage.install.
Print Assumptions NatDefinitionStage.wf_pins.
