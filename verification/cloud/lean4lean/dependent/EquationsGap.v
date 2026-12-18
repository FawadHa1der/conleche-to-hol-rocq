(** A checked family where an ordinary, unmodified Checker.infer
    declines because of its depth bound. The inputs have linear size
    and use two ordinary binders in an empty declaration environment.
    The result concerns the pinned fuel parameter, not wall-clock time. *)
From LeanPort Require Import Syntax Checker VerifyExpr.
From Joint Require Import EquationsDecision EquationsSynthesis EquationsFast
  EquationsSpeed EquationsTower EquationsBatch EquationsRendering EquationsOrdinary
  Injectivity.
Import ListNotations Batch Ordinary Rendering FastInference Tower.
Set Implicit Arguments.
Unset Strict Implicit.

Module Gap.
Local Abbreviation E := venv_empty.
Definition context k := [term k; Tower.endo (term k)].
Definition call := VApp (VBVar 1) (VBVar 0).
Definition inputs k := locals (context k).

Lemma lift_term k n : vliftN n 0 (term k) = term k.
Proof. exact (@vclosedN_vliftN_eq _ n 0 (closed_term k)). Qed.

Lemma endo_clear k : Tower.endo (term k) = VForallE (term k) (term k).
Proof. unfold Tower.endo, vlift. now rewrite lift_term. Qed.

Lemma render_setup k : renderContext (context k) = setup k.
Proof.
  unfold context, setup, P, Batch.endo, Tower.endo, vlift.
  cbn [renderContext render]. now rewrite lift_render.
Qed.

Lemma endo_checked k :
  checkedAsType FastInference.compare 2 0 [] (Tower.endo (term k)) =
  respond (VLIMax (VLSucc VLZero) (VLSucc VLZero)).
Proof.
  rewrite endo_clear. unfold checkedAsType. cbn [checkedInfer].
  rewrite term_checked, term_checked. reflexivity.
Qed.

Lemma setup_checked k :
  contextRun FastInference.compare 2 0 (context k) = Some true.
Proof.
  unfold context. cbn [contextRun]. rewrite endo_checked.
  unfold checkedAsType. rewrite term_checked. reflexivity.
Qed.

Theorem first_answer k : attempt 2 0 (context k) call = respond (term k).
Proof.
  unfold attempt. rewrite setup_checked. cbn [call checkedInfer].
  unfold context, vlookup_fn. cbn [nth_error].
  rewrite (@vclosedN_vliftN_eq _ 2 0 (closed_endo (closed_term k))), endo_clear, lift_term.
  change (checkApplication FastInference.compare 2 [term k; VForallE (term k) (term k)]
    (VForallE (term k) (term k)) (term k) (VBVar 0) = respond (term k)).
  unfold checkApplication, FastInference.compare. cbn [NestRun.headRun NestRun.headStep].
  rewrite same_term. unfold vinst0. rewrite (vclosedN_vinst_eq _ (closed_term k)). reflexivity.
Qed.

Theorem inference k : VCtxWF E 0 (context k) /\ VInferType E 0 vpat_empty (context k) call (term k).
Proof. apply synthesize_exact. symmetry. exact (attempt_exact (first_answer k)). Qed.

Theorem typing k : VHasType E 0 (context k) call (term k).
Proof.
  destruct (inference k) as [wg ht].
  exact (VInferType_hasType (PatternParamsFor_empty empty_injectivity) wg ht).
Qed.

Theorem translate k :
  VTrCtx [] E [] (setup k) (inputs k) /\ VTrTyping [] E [] (inputs k) Call (P k) call (term k).
Proof.
  pose proof (proj1 (inference k)) as wg. rewrite <- render_setup.
  exact (conj (print_context wg) (print_typing wg (typing k))).
Qed.

Definition size k :=
  Squaring.nodes call + Squaring.nodes (term k) + Squaring.nodes (Tower.endo (term k)).

Theorem linear_size k : size k = size 0 + (3 * S (Squaring.nodes power))*k.
Proof.
  pose proof (size_formula k) as z. unfold argId in z. cbn [Squaring.nodes] in z.
  unfold size. rewrite !endo_clear. cbn [Squaring.nodes]. lia.
Qed.

Theorem ordinary_tower_gap k :
  let h := 10+k in
  VTrCtx [] E [] (setup h) (inputs h) /\
  VTrTyping [] E [] (inputs h) Call (P h) call (term h) /\
  VInferType E 0 vpat_empty (context h) call (term h) /\
  (forall n, n <= tower h + 2 -> Checker.infer n [] [] (setup h) Call = Decline OutOfFuel) /\
  attempt 2 0 (context h) call = respond (term h).
Proof.
  intros h. destruct (translate h) as [ctx term_ok].
  split; [exact ctx|]. split; [exact term_ok|]. split; [exact (proj2 (inference h))|].
  split; [intros n le; exact (@large_infer_lower_bound k n le)|apply first_answer].
Qed.

Example fast_20 : fast_synthesize 0 (context 20) call = Some (term 20).
Proof. vm_compute. reflexivity. Qed.

Print Assumptions translate.
Print Assumptions linear_size.
Print Assumptions ordinary_tower_gap.
Print Assumptions fast_20.
End Gap.
