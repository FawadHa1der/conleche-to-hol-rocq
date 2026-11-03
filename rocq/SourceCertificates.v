(** Compose the actual proof/structure certificate dispatcher. Fast proof
    classification and installed structure laws remain explicit environment
    obligations; the infer-only fallback is supplied by its executed proof. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall
  OpenTyping SourceFrame SourceContext SourceClaims SourceDefEq CoreReduction
  CoreCertificates PropRead.
Unset Implicit Arguments.
Module SourceCertificates.
Import BlockInstallation CoreReduction CoreCertificates OpenTyping SourceFrame SourceContext.
Section Certificates.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat).
Definition Point d e := forall gamma rho,
  Frame d e -> CtxOkS (em_cval m) env phi d gamma e ->
  Sat (em_cval m) env phi gamma rho -> LeavesGr (em_cval m) env phi d e rho ->
  WellDenoted (em_cval m) env phi rho (readAt d e) ->
  interp (em_cval m) env phi rho (readAt d e)=pt.
Variable r : Calls.
Hypothesis fast_point : forall d e, PropRead.isProofFast env e=true -> Point d e.
Hypothesis fallback : forall d a b, proofIrrel r env d a b=ret true -> SourceClaims.DefEq env m phi d a b.
Theorem prop_irrel : forall d a b, propIrrel r env d a b=ret true -> SourceClaims.DefEq env m phi d a b.
Proof.
  intros d a b h; unfold propIrrel in h.
  destruct (PropRead.notProofFast env a || PropRead.notProofFast env b); [discriminate|].
  destruct (PropRead.isProofFast env a && PropRead.isProofFast env b) eqn:hp; [|apply fallback; exact h].
  apply andb_true_iff in hp as [ha hb].
  intros gamma rho hfa hfb hca hcb hs hga hgb hwa hwb hna hnb.
  exfalso; apply hna; exact (fast_point d a ha gamma rho hfa hca hs hga hwa).
Qed.
Hypothesis eta : forall d a b, structEtaCert r env d a b=ret true -> SourceClaims.DefEq env m phi d a b.
Hypothesis unit : forall d a b, structUnitCert r env d a b=ret true -> SourceClaims.DefEq env m phi d a b.
Theorem stuck_irrel : forall d a b, stuckIrrel r env d a b=ret true -> SourceClaims.DefEq env m phi d a b.
Proof.
  intros d a b h; unfold stuckIrrel in h.
  apply bind_ok in h as [ea [ha h]]; destruct ea; [apply eta; exact ha|].
  apply bind_ok in h as [eb [hb h]]; destruct eb; [apply SourceDefEq.symm,eta; exact hb|].
  apply bind_ok in h as [eu [hu h]]; destruct eu; [apply unit; exact hu|apply fallback; exact h].
Qed.
End Certificates.
End SourceCertificates.
Print Assumptions SourceCertificates.prop_irrel.
Print Assumptions SourceCertificates.stuck_irrel.
