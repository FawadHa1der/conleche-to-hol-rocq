(** Tight source and target characterization including the returned
    expression. The index test is independent of its semantic model.
    Full inference checks the side condition that the light lane skips. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas.
From ConLeche Require Import Syntax Kernel BlockInstall CoreReduction CoreKnot.
From Joint Require Import SepBridge StratChain NestClassGuard NestClassDiagonal
  NestClassKernel NestClassTower NestClassKnot NestClassFuel.
Import ListNotations BlockInstallation CoreReduction.
Unset Implicit Arguments.
Local Abbreviation E := venv_empty.

Definition asserted_type n m := repeat_type (gate n m).

Lemma gate_abstract n m d k :
  abstract1 (toCon (gate n m)) d k = toCon (gate n m).
Proof.
  rewrite gate_shape. unfold fn, arg. cbn [abstract1]. now rewrite !tower_abstract.
Qed.

Lemma gate_lift n m k : liftN 1 k (toCon (gate n m)) = toCon (gate n m).
Proof. rewrite gate_shape. unfold fn, arg. cbn [liftN]. now rewrite !tower_lift. Qed.

Lemma gate_closed n m : vlift (gate n m) = gate n m.
Proof.
  unfold gate, NestClassGuard.guard, identity_at, repeat_type.
  rewrite !stairs_lift. unfold vlift. cbn [vliftN].
  change (VApp (VLam (VForallE (vlift (stairs m)) (vliftN 1 1 (stairs m)))
    strat_bottom) (VLam (vlift (stairs n)) (VBVar 0)) =
    VApp (VLam (VForallE (stairs m) (stairs m)) strat_bottom)
      (VLam (stairs n) (VBVar 0))).
  rewrite !stairs_lift.
  assert (h : vliftN 1 1 (stairs m) = stairs m).
  { apply vclosedN_vliftN_eq.
    apply (@vclosedN_mono _ 0 1 (Nat.le_0_l 1)).
    exact (proj1 (VIsDefEq_closedN (VEnvWF_closed VEnvWF_empty)
      (stairs_prop m) I)). }
  now rewrite h.
Qed.

Theorem expected_translation n m : expected n m = toCon (asserted_type n m).
Proof.
  unfold expected, asserted_type, repeat_type.
  rewrite gate_abstract, gate_closed. reflexivity.
Qed.

Theorem precise_lean n m :
  VHasType E 0 [] (query n m) (asserted_type n m) <-> n = m.
Proof.
  split; [intro h; apply query_lean; now exists (asserted_type n m)|].
  intros <-. exact (identity_at_typed (VIsDefEq_refl_l
    (guard_beta VEnvWF_empty (ex_intro _ VLZero (stairs_prop n))
      (strat_bottom_typed E 0 [])))).
Qed.

Lemma infer_identity D a T :
  Infer D [] (ELam a (EBVar 0)) T -> T = EForall a (liftN 1 0 a).
Proof.
  intro h. inversion h; subst.
  match goal with h : Infer _ _ (EBVar _) _ |- _ => inversion h; subst end.
  match goal with h : nth_error _ 0 = _ |- _ =>
    cbn [nth_error] in h; injection h; intro; subst end.
  reflexivity.
Qed.

Theorem precise_kernel D n m T :
  Infer D [] (toCon (query n m)) T <->
    T = toCon (asserted_type n m) /\ VHasType E 0 [] (query n m) (asserted_type n m).
Proof.
  assert (unique : forall A, Infer D [] (toCon (query n m)) A -> A = expected n m).
  { intros A h. rewrite (infer_identity D (toCon (gate n m)) _ h).
    unfold expected. now rewrite gate_lift, gate_abstract. }
  rewrite <- expected_translation, precise_lean, <- (query_kernel D).
  split.
  - intro h. split; [now apply unique|now exists T].
  - intros [-> [A h]]. now rewrite <- (unique A h).
Qed.

Theorem precise_full mode k D n m T :
  infer (CoreKnot.pureKnot mode k) D 0 (toCon (query n m)) = ret T <->
    Nat.max n m + 7 <= k /\ Infer D [] (toCon (query n m)) T.
Proof.
  rewrite query_cost, precise_kernel, <- expected_translation, precise_lean.
  destruct (Nat.ltb_spec k (Nat.max n m + 7)) as [lt|le].
  - split; [discriminate|intros [h _]; lia].
  - destruct (Nat.eqb_spec n m) as [eq|ne].
    + split; [intro h; injection h; intro; auto|intros [_ [-> _]]; reflexivity].
    + split; [discriminate|tauto].
Qed.

Theorem precise_source mode k D n m T :
  infer (CoreKnot.pureKnot mode k) D 0 (toCon (query n m)) = ret T <->
    Nat.max n m + 7 <= k /\ T = toCon (asserted_type n m) /\
    VHasType E 0 [] (query n m) (asserted_type n m).
Proof. now rewrite precise_full, precise_kernel. Qed.

Theorem unchecked_prediction mode k D n m :
  2 <= k ->
  inferIO (CoreKnot.pureKnot mode k) D 0 (toCon (query n m)) = ret (toCon (asserted_type n m)).
Proof. intro le. rewrite <- expected_translation. now apply unchecked_query. Qed.

Print Assumptions expected_translation.
Print Assumptions precise_lean.
Print Assumptions precise_kernel.
Print Assumptions precise_full.
Print Assumptions precise_source.
Print Assumptions unchecked_prediction.
