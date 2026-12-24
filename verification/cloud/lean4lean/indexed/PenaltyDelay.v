(** A solver without a depth promise can be charged a first
    positive-input question for free. Mask that question by a
    sufficiently large but bounded term in the hidden output. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum HiddenModel HiddenCount HiddenSolve SharedCNF ZeroFace SparseGate
  SparseQueries SparseLast SparseLastCost SparseCap SparseUpper SparseRank.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import PenaltyRay PenaltyUpper PenaltyHeight.

Definition delay d D := VLIMax (lift_input d D) (input d).
Definition cover d D v := VLMax v (delay d D).

Lemma delay_value d D xs : val xs (delay d D) =
  if val xs (input d) =? 0 then 0 else val xs (input d) + D.
Proof.
  unfold delay. cbn [vlevel_eval]. rewrite (proj2 (proj2 (lifted d D))).
  unfold vlevel_imax_nat. destruct (val xs (input d));cbn [Nat.eqb];lia.
Qed.

Lemma delay_scoped d D v : vlevel_wf (arity d) v ->
  vlevel_wf (arity d) (cover d D v).
Proof. intro wf. exact (conj wf (conj (proj1 (lifted d D)) (input_wf d))). Qed.

Lemma delay_zero d : val [1] (input d) = 0.
Proof.
  induction d as [|d ih];[reflexivity|]. cbn [input vlevel_eval].
  rewrite ih. destruct d;reflexivity.
Qed.

Theorem invariant d D v : vlevel_wf (arity d) v ->
  (collapsed (world_at d (cover d D v)) <-> collapsed (world_at d v)).
Proof.
  intro wf. pose proof (@delay_scoped d D v wf) as wd.
  set (c := Nat.max (val (ones d) (cover d D v)) (S D)).
  assert (upper : val (ones d) v <= c).
  { unfold c,cover. cbn [vlevel_eval]. lia. }
  rewrite (@calibrated d _ c wd (Nat.le_max_l _ _)),(@calibrated d _ c wf upper).
  assert (same : val [1] (cover d D v) = val [1] v).
  { unfold cover. cbn [vlevel_eval]. rewrite delay_value,delay_zero. apply Nat.max_0_r. }
  rewrite same.
  assert (iff_w : forall w, c < val (encode d (bits w) (S c)) (cover d D v) <->
                            c < val (encode d (bits w) (S c)) v).
  { intro w. pose proof (@cheap d (bits w) (S c) d (le_n _)) as cheap.
    assert (le : S D <= c) by apply Nat.le_max_r.
    unfold cover. cbn [vlevel_eval]. rewrite delay_value. destruct (_ =? _);lia. }
  setoid_rewrite iff_w. reflexivity.
Qed.

Fixpoint simulator d D n (t:machine n) : machine n :=
  match t in machine k return machine k with
  | stop b => stop b
  | query xs next => query xs (fun y =>
        simulator d D (next (Nat.max y (val xs (delay d D)))))
  end.

Lemma mimic d D n (t:machine n) v :
  run (simulator d D t) v = run t (cover d D v).
Proof. induction t as [b|n xs f ih];[reflexivity|]. cbn [simulator run]. apply ih. Qed.

Definition cost xs := S (fold_right Nat.max 0 xs).

Lemma hides d xs v : vlevel_wf (arity d) v -> depth v = 1 ->
  0 < val xs (input d) ->
  val xs (cover d (cost xs) v) = val xs (input d) + cost xs.
Proof.
  intros wf dep pos.
  assert (top : forall i, nth i xs 0 <= fold_right Nat.max 0 xs).
  { clear. induction xs as [|x xs ih];intros [|i];cbn;try lia. specialize (ih i). lia. }
  pose proof (@small (arity d) xs v (fold_right Nat.max 0 xs) wf (fun i _ => top i)).
  unfold cover,cost. cbn [vlevel_eval]. rewrite delay_value.
  rewrite (proj2 (Nat.eqb_neq (val xs (input d)) 0) ltac:(lia)). lia.
Qed.

Definition competitors d v :=
  vlevel_wf (arity d) v /\ depth v = 1 /\
    forall xs, val xs (input d) = 0 -> val xs v = 1.

Lemma zero_same d xs v D : competitors d v -> val xs (input d) = 0 ->
  val xs (cover d D v) = 1.
Proof.
  intros [_ [_ hit]] zero. unfold cover. cbn [vlevel_eval].
  rewrite delay_value, (hit xs zero),zero. reflexivity.
Qed.

Lemma common d xs v : competitors d v ->
  val xs (cover d (cost xs) v) = if val xs (input d) =? 0 then 1 else val xs (input d) + cost xs.
Proof.
  intro ready. destruct (Nat.eqb_spec (val xs (input d)) 0) as [z|ne].
  - now apply zero_same.
  - destruct ready as [wf [dep _]]. apply hides;auto;lia.
Qed.

Lemma reference d : competitors d (baseline d).
Proof.
  destruct (base d) as [wf [dep _]]. split;[exact wf|]. split;[exact dep|].
  intros xs zero. unfold baseline. cbn [vlevel_eval]. now rewrite zero.
Qed.

Lemma rival w : 0 < length w -> competitors (length w) (changed w).
Proof.
  intro pos. destruct (alternative w) as [wf dep]. split;[exact wf|]. split;[exact dep|].
  intros xs zero. unfold changed. cbn [vlevel_eval]. rewrite (@zero_gate w xs pos zero).
  exact (eq_trans (Nat.max_0_r _) (proj2 (proj2 (reference _)) xs zero)).
Qed.

Print Assumptions delay_value.
Print Assumptions delay_scoped.
Print Assumptions delay_zero.
Print Assumptions invariant.
Print Assumptions mimic.
Print Assumptions hides.
Print Assumptions zero_same.
Print Assumptions common.
Print Assumptions reference.
Print Assumptions rival.
