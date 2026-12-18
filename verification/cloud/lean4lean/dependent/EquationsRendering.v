(** A right inverse to the pinned translation on typed pure syntax
    with no universe parameters. The translation is the original
    inductive VTrExprS and retains all of its typing premises. *)
From LeanPort Require Import Syntax Checker CheckerSoundness VerifyExpr.
From Joint Require Import EquationsDecision EquationsBatch.
Import ListNotations Batch.
Set Implicit Arguments.
Unset Strict Implicit.

Module Rendering.
Local Abbreviation E := venv_empty.
Definition locals G : VLCtx := {| vl_free := []; vl_bound := map VLLam G |}.

Fixpoint renderContext G :=
  match G with
  | [] => empty_context
  | A :: G' => push_binding (renderContext G') (render A) None
  end.

Lemma ctx_locals G : vl_ctx (locals G) = G.
Proof.
  induction G as [|A G ih]; [reflexivity|].
  change (A :: vl_ctx (locals G) = A :: G). now rewrite ih.
Qed.

Lemma level_ok {u} : vlevel_wf 0 u -> TrLevel [] (renderLevel u) u.
Proof.
  unfold TrLevel. induction u; cbn [vlevel_wf renderLevel vlevel_of_level]; [reflexivity|
    intro h; now rewrite (IHu h)|intros [h p]; now rewrite (IHu1 h), (IHu2 p)|
    intros [h p]; now rewrite (IHu1 h), (IHu2 p)|lia].
Qed.

Lemma local_canonical {G i A} :
  VLookup G i A -> vl_bvar (locals G) i = Some (VBVar i, A).
Proof.
  intro h. induction h as [A G|A G i B hb ih]; [reflexivity|].
  change (vl_lookup_bound (vl_bound (locals G)) i (1+0) = Some (VBVar (S i), vlift B)).
  rewrite (@vl_lookup_bound_shift_at _ i 0 1 0 _ _ (Nat.le_refl _) ih).
  destruct i; reflexivity.
Qed.

Lemma print_term {G x} :
  VCtxWF E 0 G -> VExprWF E 0 G x ->
  VTrExprS [] E [] (locals G) (render x) x.
Proof.
  revert G. induction x as [i|u|z ls|f ih a ia|A ih b ib|A ih B ib];
    intros G wg tx; cbn [render].
  - destruct (VExprWF_bvar_inv VEnvWF_empty wg tx) as [A ha].
    eapply VTrExprS_bvar; [exact (local_canonical ha)|]. rewrite ctx_locals. exact (VDF_bvar ha).
  - destruct tx as [T h]. constructor. apply level_ok. exact (VIsDefEq_sort_inv_l h).
  - destruct (VExprWF_const_inv VEnvWF_empty wg tx) as [ci [bad _]]. discriminate.
  - destruct (VExprWF_app_inv VEnvWF_empty wg tx) as [A [B [tf ta]]].
    eapply VTrExprS_app.
    + rewrite ctx_locals. exact tf.
    + rewrite ctx_locals. exact ta.
    + exact (ih _ wg (ex_intro _ _ tf)).
    + exact (ia _ wg (ex_intro _ _ ta)).
  - destruct (VExprWF_lam_inv VEnvWF_empty wg tx) as [[u hu] body].
    apply VTrExprS_lam.
    + rewrite ctx_locals. now exists u.
    + exact (ih _ wg (ex_intro _ _ hu)).
    + exact (ib _ (vctx_cons wg hu) body).
  - destruct (expr_pi_inv tx) as [[u hu] [v hv]].
    apply VTrExprS_pi.
    + rewrite ctx_locals. now exists u.
    + rewrite ctx_locals. now exists v.
    + exact (ih _ wg (ex_intro _ _ hu)).
    + exact (ib _ (vctx_cons wg hu) (ex_intro _ _ hv)).
Qed.

Lemma print_expr {G x} :
  VCtxWF E 0 G -> VExprWF E 0 G x ->
  VTrExpr [] E [] (locals G) (render x) x.
Proof.
  intros wg tx. exists x. split; [exact (print_term wg tx)|]. rewrite ctx_locals. exact tx.
Qed.

Lemma print_context {G} :
  VCtxWF E 0 G -> VTrCtx [] E [] (renderContext G) (locals G).
Proof.
  induction G as [|A G ih]; [intros _; split; constructor|].
  intros [wg [u hu]]. destruct (ih wg) as [fr bd].
  split; [exact fr|]. apply VTrBoundCtx_lam.
  - exact bd.
  - exact (print_expr wg (ex_intro _ _ hu)).
  - change (VIsType E 0 (vl_ctx (locals G)) A). rewrite ctx_locals. now exists u.
Qed.

Theorem print_typing {G x T} :
  VCtxWF E 0 G -> VHasType E 0 G x T ->
  VTrTyping [] E [] (locals G) (render x) (render T) x T.
Proof.
  intros wg tx. destruct (VIsDefEq_isType VEnvWF_empty wg tx) as [u ut].
  split; [exact (print_expr wg (ex_intro _ _ tx))|].
  split; [exact (print_expr wg (ex_intro _ _ ut))|]. rewrite ctx_locals. exact tx.
Qed.

Print Assumptions print_term.
Print Assumptions print_context.
Print Assumptions print_typing.
End Rendering.
