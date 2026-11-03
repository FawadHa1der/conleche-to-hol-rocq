(** The complete source definition branch preserves both structural and WF
    Nat certificates together with the actual model and scope invariant. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall CoreNative CoreReduction
  SourceKnot SourceValues SourceScopes SourceCertifiedNat EnvironmentGrowth NatOperationChecks
  NatEquationInstall NatEquationInvariant NatDefinitionStage NatWfChecks NatWfInvariant.
Import ListNotations.
Unset Implicit Arguments.
Module NatCertifiedDefinition.
Import BlockInstallation CoreNative CoreReduction NatOperationChecks NatWfChecks.
Section Model.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (r : Calls).
Hypothesis calls : forall phi, SourceKnot.Sound env m phi r.
Definition install : forall pins cv value hint env',
  SourceScopes.Scoped env -> NatEquationInvariant.Certified env (em_cval m) ->
  NatWfInvariant.Certified env (em_cval m) ->
  NatDefinitionStage.check (checkerOps r) pins env cv value hint=ret env' ->
  {out : EnvModel env' & EnvironmentGrowth.Grows env (em_cval m) env' (em_cval out) /\
    SourceScopes.Scoped env' /\ NatEquationInvariant.Certified env' (em_cval out) /\
    NatWfInvariant.Certified env' (em_cval out)}.
Proof.
  intros pins cv value hint env' hscope hstruct hwf h.
  destruct (NatDefinitionStage.run (checkerOps r) pins env cv value hint env' h) as [ht [hv [-> [hn hw]]]].
  exists (NatEquationInstall.outModel env m r calls cv value hint ht hv); split.
  - exact (NatEquationInstall.growth env m r calls cv value hint ht hv).
  - split.
    + apply SourceScopes.cons; [exact hscope|].
      apply (SourceScopes.checked (checkerOps r) env cv value (CIDefn cv value hint));
        [reflexivity|intros v he; inversion he; reflexivity|exact ht|exact hv].
    + split.
      * exact (NatEquationInvariant.definition env m r calls cv value hint ht hv hstruct hn).
      * exact (NatWfInvariant.definition env m r calls cv value hint ht hv hwf pins hw).
Defined.
Theorem native_pins : NatEquationInvariant.Certified env (em_cval m) ->
  NatWfInvariant.Certified env (em_cval m) -> forall (phi : Name->nat) c,
  Name_mem c binaryNames=true -> natOpStored env c=true ->
  natOpGuard env c=true /\ natOpStoredOk env c=true.
Proof.
  intros hs hw phi; apply (SourceCertifiedNat.pins env m phi hs).
  exact (NatWfInvariant.pins env (em_cval m) hw phi).
Qed.
End Model.
End NatCertifiedDefinition.
Print Assumptions NatCertifiedDefinition.install.
Print Assumptions NatCertifiedDefinition.native_pins.
