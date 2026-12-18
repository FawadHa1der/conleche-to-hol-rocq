(** A family with an exponential separation in required fuel.

    [iterate k] squares the identity function [k] times. A beta
    evaluator needs precisely [3 * 2^k - 2] steps at the weak head of
    [t k]. A checker comparing [t k] to itself by head reduction pays
    that cost. Literal comparison avoids the entire reduction. *)
From Joint Require Import EquationsDecision EquationsSynthesis EquationsFast
  EquationsProof NestRun.
Import ListNotations FastInference.
Set Implicit Arguments.
Unset Strict Implicit.

Module Squaring.
Definition prop := VSort VLZero.
Definition ty := VSort (VLSucc VLZero).
Definition fn := VForallE ty ty.
Definition ident := VLam ty (VBVar 0).
Definition square := VLam fn (VLam ty (VApp (VBVar 1) (VApp (VBVar 1) (VBVar 0)))).

Fixpoint iterate k :=
  match k with 0 => ident | S j => VApp square (iterate j) end.
Definition t k := VApp (iterate k) prop.
Definition ctx k := [t k].
Definition input k := VApp (VLam (t k) (VBVar 0)) (VBVar 0).

Fixpoint nodes (x : VExpr) : nat :=
  match x with
  | VLam f a | VApp f a | VForallE f a => S (nodes f + nodes a)
  | _ => 1
  end.

Lemma input_size k : nodes (input k) + nodes (t k) = 14 + 24*k.
Proof.
  assert (h : nodes (iterate k) = 3 + 12*k).
  { induction k; [reflexivity|]. change (12 + nodes (iterate k) = 3 + 12*S k). lia. }
  change (S (S (S (nodes (iterate k) + 1) + 1) + 1) + S (nodes (iterate k) + 1) = 14 + 24*k).
  lia.
Qed.

Lemma iterate_closed k : vclosedN 0 (iterate k).
Proof.
  induction k; cbn [iterate ident square fn ty vclosedN]; repeat split; auto; lia.
Qed.

Lemma t_closed k : vclosedN 0 (t k).
Proof. exact (conj (iterate_closed k) I). Qed.

Lemma same_t k : same (t k) (t k) = true.
Proof.
  assert (e : same (iterate k) (iterate k) = true).
  { induction k; [reflexivity|exact IHk]. }
  unfold t. cbn [same]. now rewrite e.
Qed.

Lemma quick k G : checkedInfer FastInference.compare 1 0 G (t k) = respond ty.
Proof.
  assert (h : checkedInfer FastInference.compare 1 0 G (iterate k) = respond fn).
  { induction k; [reflexivity|].
    cbn [iterate checkedInfer]. rewrite IHk. reflexivity. }
  cbn [t checkedInfer]. rewrite h. reflexivity.
Qed.

Theorem one_step k : attempt 1 0 (ctx k) (input k) = respond (t k).
Proof.
  unfold attempt, ctx, input. cbn [contextRun checkedAsType checkedInfer].
  unfold checkedAsType. rewrite quick, quick. cbn [continueWith accepted optAnd vlookup_fn nth_error].
  rewrite (@vclosedN_vliftN_eq _ 1 0 (t_closed k)).
  change (checkApplication FastInference.compare 1 [t k] (VForallE (t k) (t k))
    (t k) (VBVar 0) = respond (t k)).
  unfold checkApplication, FastInference.compare. cbn [headRun headStep].
  rewrite same_t. unfold vinst0. rewrite (vclosedN_vinst_eq _ (t_closed k)). reflexivity.
Qed.

Theorem squaring_inference k :
  VCtxWF venv_empty 0 (ctx k) /\ VInferType venv_empty 0 vpat_empty (ctx k) (input k) (t k).
Proof. apply synthesize_exact. symmetry. exact (attempt_exact (one_step k)). Qed.

(** Exact fuel required by weak head evaluation. *)
Fixpoint cost k :=
  match k with
  | 0 => 1
  | S i => 2 + cost i + cost i
  end.

Theorem cost_formula k : cost k + 2 = 3 * 2 ^ k.
Proof. induction k; cbn [cost Nat.pow] in *; lia. Qed.

Lemma square_step k x n :
  headRun (S (S n)) (VApp (iterate (S k)) x) =
  headRun n (VApp (iterate k) (VApp (iterate k) x)).
Proof.
  change (headRun n (vinst0
    (VApp (vliftN 1 0 (iterate k)) (VApp (vliftN 1 0 (iterate k)) (VBVar 0))) x) = headRun n (VApp (iterate k) (VApp (iterate k) x))).
  change (headRun n (VApp (vinst0 (vlift (iterate k)) x) (VApp (vinst0 (vlift (iterate k)) x) (vliftN 0 0 x))) = headRun n (VApp (iterate k) (VApp (iterate k) x))). rewrite !vinst0_vlift, vliftN_zero. reflexivity.
Qed.

Lemma exact_head k x n :
  headRun (cost k + n) (VApp (iterate k) x) = headRun n x.
Proof.
  revert x n. induction k; intros x n.
  - change (headRun n (vliftN 0 0 x) = headRun n x). now rewrite vliftN_zero.
  - cbn [cost]. rewrite <- !Nat.add_assoc. change (headRun (S (S (cost k + (cost k + n)))) (VApp (iterate (S k)) x) = headRun n x).
    rewrite square_step, IHk, IHk. reflexivity.
Qed.

Lemma head_required k x : headRun (cost k) (VApp (iterate k) x) = None.
Proof.
  rewrite <- (Nat.add_0_r (cost k)), exact_head. reflexivity.
Qed.

Lemma timeout k x n : n <= cost k -> headRun n (VApp (iterate k) x) = None.
Proof.
  intro le. destruct (headRun n (VApp (iterate k) x)) eqn:q; [|reflexivity].
  pose proof (headRun_mono q le) as bad. rewrite head_required in bad. discriminate.
Qed.

Lemma no_proof k G n : isProof n G (t k) <> Some true.
Proof.
  destruct n as [|n].
  - unfold isProof. destruct (inferTypeRun 0 G (t k)) as [T|]; try discriminate.
    destruct (inferTypeRun 0 G T); discriminate.
  - unfold isProof. rewrite (inferTypeRun_mono (checkedInfer_erases (quick k G))
      (proj1 (Nat.succ_le_mono 0 n) (Nat.le_0_l n))). discriminate.
Qed.

Lemma no_conversion k G n :
  n <= S (cost k) -> runConvert n G (t k) (t k) <> Some true.
Proof.
  intros le. destruct n as [|n]; [discriminate|]. cbn [runConvert].
  destruct (isProof n G (t k)) as [[|]|] eqn:h; [now exfalso; apply (@no_proof k G n)| |discriminate].
  unfold t. rewrite (@timeout k prop n (proj2 (Nat.succ_le_mono _ _) le)). discriminate.
Qed.

Lemma no_general k G n :
  n <= S (cost k) -> runGeneral n G (t k) (t k) <> Some true.
Proof.
  intros le. unfold runGeneral. destruct (inferTypeRun n G (t k)) as [T|]; [|discriminate].
  destruct (runTypes n G T T) as [[|]|]; [exact (@no_conversion k G n le)|discriminate|discriminate].
Qed.

Lemma no_attempt k n :
  n <= S (cost k) -> checkedInfer runGeneral n 0 (ctx k) (input k) <> respond (t k).
Proof.
  intros le. unfold input, ctx. cbn [checkedInfer]. unfold vlookup_fn. cbn [nth_error].
  rewrite (@vclosedN_vliftN_eq _ 1 0 (t_closed k)).
  destruct (checkedInfer runGeneral n 0 [t k] (t k)) as [[X|]|]; try discriminate.
  cbn [continueWith]. destruct (NestAsSort.checkSortHead n X) as [[u|]|]; try discriminate.
  cbn [continueWith]. unfold checkApplication.
  destruct n as [|n]; [discriminate|]. cbn [headRun headStep continueWith respond].
  destruct (runGeneral (S n) [t k] (t k) (t k)) as [[|]|] eqn:h; try discriminate.
  exfalso. exact (@no_general k [t k] (S n) le h).
Qed.

Theorem baseline_times_out k n : n <= S (cost k) -> rawInfer n 0 (ctx k) (input k) = None.
Proof.
  intro le. destruct (rawInfer n 0 (ctx k) (input k)) as [o|] eqn:h; [|reflexivity].
  pose proof (proj2 (rawInfer_exact h _) (squaring_inference k)) as e. subst o.
  unfold rawInfer in h. destruct (contextRun runGeneral n 0 (ctx k)) as [[|]|]; try discriminate.
  exfalso. exact (@no_attempt k n le h).
Qed.

Theorem exponential_fuel_gap k :
  nodes (input k) + nodes (t k) = 14 + 24*k /\
  VInferType venv_empty 0 vpat_empty (ctx k) (input k) (t k) /\
  (forall n, n + 1 <= 3 * 2 ^ k -> rawInfer n 0 (ctx k) (input k) = None) /\
  attempt 1 0 (ctx k) (input k) = respond (t k).
Proof.
  split; [apply input_size|]. split; [exact (proj2 (squaring_inference k))|].
  split; [intros n le; apply baseline_times_out; pose proof (cost_formula k); lia|apply one_step].
Qed.

Example fast_100 : fast_synthesize 0 (ctx 100) (input 100) = Some (t 100).
Proof. vm_compute. reflexivity. Qed.

Print Assumptions exact_head.
Print Assumptions cost_formula.
Print Assumptions squaring_inference.
Print Assumptions exponential_fuel_gap.
Print Assumptions fast_100.
End Squaring.
