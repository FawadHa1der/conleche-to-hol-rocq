(** Full executable inference agrees with *both* relational kernels
    on this unbounded diagonal family. The lighter infer-only lane always
    returns the same predicted type as a successful full check would.
    The fuel bound measures recursion depth, not running time or size.
    This is an execution theorem for pureKnot, outside the x64 backend. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas.
From ConLeche Require Import Syntax LevelCompare BlockInstall Kernel CoreLiterals
  CoreReduction CoreInference CoreDefEq CoreKnot.
From Joint Require Import SepBridge NestClassKernel NestClassTower NestClassMismatch.
Import ListNotations BlockInstallation CoreReduction CoreDefEq.
Unset Implicit Arguments.

Local Opaque knot.

Lemma mismatch_pi mode k D d a b c e :
  defeq (knot mode k) D d a c = ret false -> a <> c ->
  defeq (knot mode (S k)) D d (EForall a b) (EForall c e) = ret false.
Proof.
  intros eq ne. rewrite defeq_step. unfold defeqBody, quickDefEq.
  destruct (CoreLiterals.eqExpr (EForall a b) (EForall c e)) eqn:h.
  - apply CoreLiterals.eqExpr_true in h. congruence.
  - cbn [bind ret isBoolTrue]. rewrite eq. reflexivity.
Qed.

Lemma tower_inj n m : tower n = tower m -> n = m.
Proof.
  intro h. apply sync_tower. rewrite h. apply (NestKernel.sync_refl []).
  apply tower_safe.
Qed.

Lemma tower_not_sort n : ESort LZero <> tower n.
Proof. destruct n; discriminate. Qed.

Theorem knot_tower_mismatch mode k D d n m :
  Nat.max n m + 4 <= k -> n <> m ->
  defeq (knot mode k) D d (tower n) (tower m) = ret false.
Proof.
  revert k m. induction n as [|n ih]; intros [|k] [|m] le ne; try lia.
  - rewrite tower_step. change (tower 0) with (EForall (ESort LZero) (EBVar 0)).
    apply mismatch_pi; [apply reject_left; lia|apply tower_not_sort].
  - rewrite tower_step. change (tower 0) with (EForall (ESort LZero) (EBVar 0)).
    apply mismatch_pi; [apply reject_right; lia|intro eq; apply (tower_not_sort n); auto].
  - rewrite !tower_step. apply mismatch_pi; [apply ih; lia|].
    intro h. pose proof (tower_inj _ _ h). lia.
Qed.

Theorem knot_tower_compare mode k D d n m :
  Nat.max n m + 4 <= k ->
  defeq (knot mode k) D d (tower n) (tower m) = ret (n =? m).
Proof.
  intro le. destruct (Nat.eqb_spec n m).
  - subst. destruct k; [lia|]. rewrite defeq_step. apply syntactic_fast_path.
  - now apply knot_tower_mismatch.
Qed.

Definition expected n m :=
  EForall (toCon (gate n m)) (abstract1 (toCon (gate n m)) 0 0).

Local Transparent knot.

Lemma lane_app mode k D d f a :
  infer (knot mode (S k)) D d (EApp f a) =
  CoreInference.inferBody (knot mode k) D d (EApp f a).
Proof. reflexivity. Qed.

Local Opaque knot.

Theorem knot_gate mode k D d n m :
  Nat.max n m + 6 <= k ->
  infer (knot mode k) D d (toCon (gate n m)) =
    if n =? m then ret (ESort (tau 0)) else fail Invalid ParameterMismatch.
Proof.
  destruct k; [lia|]. intro le. rewrite gate_shape, lane_app.
  unfold CoreInference.inferBody, CoreInference.body.
  rewrite tower_fn by lia. cbn [bind ret].
  rewrite whnf_pi by lia. cbn [bind ret].
  rewrite tower_arg by lia. cbn [bind ret].
  unfold CoreInference.defeqArg. change (CoreInference.isEagerReduce (arg n)) with false.
  cbn [bind ret]. rewrite knot_tower_compare by lia.
  change (S n =? S m) with (n =? m). destruct (n =? m); reflexivity.
Qed.

Theorem knot_query mode k D n m :
  Nat.max n m + 7 <= k ->
  infer (knot mode k) D 0 (toCon (query n m)) =
    if n =? m then ret (expected n m) else fail Invalid ParameterMismatch.
Proof.
  destruct k; [lia|]. intro le.
  change (toCon (query n m)) with (ELam (toCon (gate n m)) (EBVar 0)).
  rewrite lane_lam. unfold lane. rewrite knot_gate by lia.
  destruct (n =? m); [|reflexivity]. cbn [bind ret].
  rewrite ensure_sort by lia.
  change (instantiate1 (EBVar 0) (EFVar 0 (toCon (gate n m))) 0)
    with (EFVar 0 (toCon (gate n m))).
  rewrite infer_bvar by lia. reflexivity.
Qed.

Local Transparent knot.

Theorem unchecked_query mode k D n m :
  2 <= k -> inferIO (knot mode k) D 0 (toCon (query n m)) = ret (expected n m).
Proof. destruct k as [|[|k]]; [lia|lia|reflexivity]. Qed.

Theorem query_agreement mode k D n m :
  Nat.max n m + 7 <= k ->
  ((exists T, infer (knot mode k) D 0 (toCon (query n m)) = ret T) <->
    VExprWF venv_empty 0 [] (query n m)).
Proof.
  intro le. rewrite knot_query, query_lean by lia.
  destruct (Nat.eqb_spec n m) as [e|e].
  - split; [intros; exact e|intro; eexists; reflexivity].
  - split; [intros [T h]; discriminate|contradiction].
Qed.

Theorem query_agreement_kernel mode k D n m :
  Nat.max n m + 7 <= k ->
  ((exists T, infer (knot mode k) D 0 (toCon (query n m)) = ret T) <->
   (exists T, Infer D [] (toCon (query n m)) T)).
Proof. intro le. rewrite query_joint. now apply query_agreement. Qed.

Print Assumptions knot_tower_compare.
Print Assumptions knot_gate.
Print Assumptions knot_query.
Print Assumptions unchecked_query.
Print Assumptions query_agreement.
Print Assumptions query_agreement_kernel.
