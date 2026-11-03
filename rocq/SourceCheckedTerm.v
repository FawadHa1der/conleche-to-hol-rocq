(** An executed infer/compare pair realizes its checked target type in an
    open source context. This is the common semantic step used by the WF
    certificate checker at depth four. *)
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall
  OpenTyping SourceFrame SourceContext SourceClaims SourceKnot SourceServices CoreReduction.
Unset Implicit Arguments.
Module SourceCheckedTerm.
Import BlockInstallation OpenTyping SourceFrame SourceContext CoreReduction.
Section Checked.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat).
Theorem claims : forall d e inferred target,
  SourceClaims.Full env m phi d e inferred -> SourceClaims.DefEq env m phi d inferred target ->
  Frame d e -> Frame d target -> forall gamma rho,
  CtxOkS (em_cval m) env phi d gamma e -> CtxOkS (em_cval m) env phi d gamma target ->
  Sat (em_cval m) env phi gamma rho ->
  LeavesGr (em_cval m) env phi d e rho -> LeavesGr (em_cval m) env phi d target rho ->
  GradedTy (em_cval m) env phi rho (readAt d target) ->
  WellDenoted (em_cval m) env phi rho (readAt d e) /\
  interp (em_cval m) env phi rho (readAt d e) ∈ˢ interp (em_cval m) env phi rho (readAt d target).
Proof.
  intros d e inferred target hi he hf hft gamma rho hc hct hs hl hlt [hwt ht].
  destruct (hi hf) as [hfi [hsub hsem]].
  destruct (hsem gamma rho hc hs hl) as [hwe [[hwi hti] hm]].
  pose proof (he gamma rho hfi hft
    (ctx_sub (em_cval m) env phi d gamma e inferred hsub hc) hct hs
    (leaves_gr_sub (em_cval m) env phi d e inferred rho hsub hl) hlt
    hwi hwt (IsTy_ne_pt hti) (IsTy_ne_pt ht)) as heq.
  rewrite heq in hm; exact (conj hwe hm).
Qed.
Theorem run : forall r, (forall phi, SourceKnot.Sound env m phi r) -> forall d e inferred target,
  opInfer (checkerOps r) env d e=ret inferred -> opDefEq (checkerOps r) env d inferred target=ret true ->
  Frame d e -> Frame d target -> forall gamma rho,
  CtxOkS (em_cval m) env phi d gamma e -> CtxOkS (em_cval m) env phi d gamma target ->
  Sat (em_cval m) env phi gamma rho ->
  LeavesGr (em_cval m) env phi d e rho -> LeavesGr (em_cval m) env phi d target rho ->
  GradedTy (em_cval m) env phi rho (readAt d target) ->
  WellDenoted (em_cval m) env phi rho (readAt d e) /\
  interp (em_cval m) env phi rho (readAt d e) ∈ˢ interp (em_cval m) env phi rho (readAt d target).
Proof.
  intros r hr d e inferred target hi he; apply (claims d e inferred target).
  - exact (SourceServices.infer env m r hr phi d e inferred hi).
  - exact (SourceServices.defeq env m r hr phi d inferred target he).
Qed.
End Checked.
End SourceCheckedTerm.
Print Assumptions SourceCheckedTerm.run.
