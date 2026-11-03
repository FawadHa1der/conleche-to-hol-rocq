(** The actual WF certificate inference/comparison calls provide semantic
    claims in the pre-insertion environment. Their open-context/statement
    typing premises are explicit pending the pinned Eq fragment proof. *)
From Stdlib Require Import Lists.List Bool.Bool micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall
  BlockPositivity OpenTyping SourceFrame SourceContext SourceConstants SourceClaims
  SourceCheckedTerm SourceKnot SourceServices CoreReduction NatOperationChecks
  NatWfChecks NatWfRunFacts.
Import ListNotations.
Unset Implicit Arguments.
Module NatWfCertificate.
Import BlockInstallation BlockPositivity OpenTyping SourceFrame SourceContext
  CoreReduction NatOperationChecks NatWfChecks NatWfRunFacts.
Lemma proof_scope : forall env c value hyps eqE proof,
  divModCertGuard env c value hyps eqE proof=true ->
  SourceConstants.ClosedWithParams [] (substConstAll c value proof).
Proof.
  intros env c value hyps eqE proof h; unfold divModCertGuard in h.
  repeat rewrite andb_true_iff in h; destruct h as [[[[[hb hf] hl] hr] hh] he].
  apply negb_true_iff in hf; apply bounded_spec in hb; unfold SourceConstants.ClosedWithParams; repeat split; auto; lia.
Qed.
Section Certificates.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (r : Calls).
Hypothesis calls : forall phi, SourceKnot.Sound env m phi r.
Let ops := checkerOps r.
Definition Claims phi c value stmt proof :=
  divModCertGuard env c value (fst stmt) (snd stmt) proof=true /\ exists T,
  SourceClaims.Full env m phi 4 (divModCertApplied (substConstAll c value proof) (map (substConst0 c value) (fst stmt))) T /\
  SourceClaims.DefEq env m phi 4 T (substConst0 c value (snd stmt)).
Theorem run_claims : forall phi c value stmts proofs,
  checkDivModCerts ops env c value stmts proofs=ret true -> Forall2 (Claims phi c value) stmts proofs.
Proof.
  intros phi c value stmts proofs h; pose proof (NatWfRunFacts.certificates ops env c value stmts proofs h) as hf; clear h.
  induction hf as [|stmt proof stmts proofs hrow hrest ih].
  - constructor.
  - constructor; [|exact ih].
    destruct hrow as [hg [T [hi he]]]; split; [exact hg|exists T; split].
    + exact (SourceServices.infer env m r calls phi 4 _ T hi).
    + exact (SourceServices.defeq env m r calls phi 4 T _ he).
Qed.
Theorem realizes : forall phi c value stmt proof,
  Claims phi c value stmt proof ->
  let applied:=divModCertApplied (substConstAll c value proof) (map (substConst0 c value) (fst stmt)) in
  let target:=substConst0 c value (snd stmt) in
  Frame 4 applied -> Frame 4 target -> forall gamma rho,
  CtxOkS (em_cval m) env phi 4 gamma applied -> CtxOkS (em_cval m) env phi 4 gamma target ->
  Sat (em_cval m) env phi gamma rho ->
  LeavesGr (em_cval m) env phi 4 applied rho -> LeavesGr (em_cval m) env phi 4 target rho ->
  GradedTy (em_cval m) env phi rho (readAt 4 target) ->
  WellDenoted (em_cval m) env phi rho (readAt 4 applied) /\
  interp (em_cval m) env phi rho (readAt 4 applied) ∈ˢ interp (em_cval m) env phi rho (readAt 4 target).
Proof.
  intros phi c value stmt proof [hg [T [hi he]]]; cbn zeta.
  exact (SourceCheckedTerm.claims env m phi 4 _ T _ hi he).
Qed.
Theorem selected : forall phi pins env2 c, checkDivModPin ops pins env env2 c=ret tt ->
  exists cv value hint ps, Env_find env2 c=Some (CIDefn cv value hint) /\ In ps pins /\
    divModPinGuard ps env c=true /\ divModCertsGuard ps env c value=true /\
    Forall (fun p=>SourceClaims.DefEq env m phi 0 (typePinStored env (fst p)) (snd p)) (divModTypePins ps c) /\
    SourceClaims.DefEq env m phi 0 value (divModDeclPin ps c) /\
    Forall2 (Claims phi c value) (divModCertStmts c) (divModCertProofs ps c).
Proof.
  intros phi pins env2 c h; destruct (NatWfRunFacts.checked ops pins env env2 c h) as [hg [cv [value [hint [ps [hf [hp [hpg [hcg [ht [hv hcert]]]]]]]]]]].
  exists cv,value,hint,ps; split; [exact hf|split; [exact hp|split; [exact hpg|split; [exact hcg|split]]]].
  - eapply Forall_impl; [|exact ht]; intros [n ty] he; exact (SourceServices.defeq env m r calls phi 0 _ _ he).
  - split; [exact (SourceServices.defeq env m r calls phi 0 _ _ hv)|].
    induction hcert as [|stmt proof stmts proofs hrow hrest ih].
    + constructor.
    + constructor; [|exact ih].
      destruct hrow as [hguard [T [hi he]]]; split; [exact hguard|exists T; split].
      * exact (SourceServices.infer env m r calls phi 4 _ T hi).
      * exact (SourceServices.defeq env m r calls phi 4 T _ he).
Qed.
End Certificates.
End NatWfCertificate.
Print Assumptions NatWfCertificate.selected.
Print Assumptions NatWfCertificate.realizes.
