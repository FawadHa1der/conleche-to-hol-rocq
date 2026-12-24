(** With every marker live, all possible repairs share a single
    witness. This uses no scope, price or syntactic edit assumption. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum ZeroFace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import SparseGate SparseQueries HiddenModel HiddenCount.
From Joint Require Import SupportWeight.

From Joint Require SupportLadder.
From Joint Require Import WinnerPeak.
From Joint Require Import WinnerErase.
From Joint Require Import WinnerFocus.
From Joint Require Import WinnerWorld.
From Joint Require Import WinnerCount.
From Joint Require Import WinnerLower.
From Joint Require Import WindowCount WindowGuard.
From Joint Require Import WindowWorld BlindRowMachine BothTotal.
From Joint Require WinnerGame.

From Joint Require Import WindowLower WindowExact WindowExactCount.

From Joint Require WindowExactLower.
From Joint Require Import MarkerCount MarkerWorld.
From Joint Require MarkerRepair MarkerSplit.
From Joint Require Import MarkerModel.

Lemma monotone u xs ys :
  (forall i, nth i xs 0 <= nth i ys 0) -> val xs u <= val ys u.
Proof.
  intro le. induction u as [|u ih|a ih b jh|a ih b jh|i];cbn [vlevel_eval];try lia.
  - unfold vlevel_imax_nat. destruct (val xs b),(val ys b);lia.
  - apply le.
Qed.

Lemma full h xs :
  code h xs=repeat true h <-> forall i, i<h -> 0<nth i xs 0.
Proof.
  induction h as [|h ih];[split;[intros;lia|reflexivity]|].
  cbn [code repeat]. split.
  - intro eq. injection eq as last rest. apply Nat.ltb_lt in last.
    intros i lt. destruct (Nat.eq_dec i h) as [->|ne];[exact last|].
    apply ih;[exact rest|lia].
  - intro pos. f_equal;[apply Nat.ltb_lt,pos;lia|apply ih;intros;apply pos;lia].
Qed.

Definition point h := SupportLadder.slots (repeat true h) 1.

Lemma point_eq h : point h=repeat 1 h.
Proof.
  unfold point. induction h;[reflexivity|]. cbn [repeat SupportLadder.slots].
  rewrite IHh. clear IHh. induction h;[reflexivity|]. cbn [repeat app]. now f_equal.
Qed.

Lemma unit h i : i<h -> nth i (point h) 0=1.
Proof.
  intro lt. rewrite point_eq. assert (b : i<length (repeat 1 h)) by now rewrite repeat_length.
  rewrite (nth_indep _ _ 1 b). apply nth_repeat.
Qed.

Lemma least h xs : code h xs=repeat true h ->
  forall i, nth i (point h) 0<=nth i xs 0.
Proof.
  intro hit. intro i. destruct (lt_dec i h).
  - rewrite unit by assumption. now apply (proj1 (full _ _) hit).
  - rewrite point_eq,nth_overflow by (rewrite repeat_length;lia). lia.
Qed.

Lemma open_at h k xs : code h xs=repeat true h ->
  S (width h k) < val xs (MarkerWorld.base h k) /\
  S (width h k) < val xs (MarkerWorld.out h k).
Proof.
  intro hit. pose proof (proj1 (proj1 (SupportWeight.signal h xs
    (strat_numeral (S (S (width h k))))) hit)) as pay.
  rewrite strat_numeral_eval in pay.
  unfold MarkerWorld.base,MarkerWorld.out,WindowWorld.out,WindowWorld.base,wrap,floor.
  cbn [vlevel_eval]. lia.
Qed.

Definition repair h k u := exists xs, code h xs=repeat true h /\
  leap u (MarkerWorld.out h k) (S (width h k)) xs.

Lemma full_unit h : code h (point h)=repeat true h.
Proof. apply full. intros. rewrite unit by assumption. lia. Qed.

Lemma high h k : S (width h k) < val (point h) (MarkerWorld.out h k).
Proof. exact (proj2 (@open_at h k _ (full_unit h))). Qed.

Theorem saturation h k u : repair h k u <->
  leap u (MarkerWorld.out h k) (S (width h k)) (point h).
Proof.
  split.
  - intros [xs [ok [low _]]]. split.
    + exact (Nat.le_trans _ _ _ (@monotone u _ _ (@least h xs ok)) low).
    + apply high.
  - intro hit. exists (point h). now split;[apply full_unit|].
Qed.

Theorem probe h k u : repair h k u <-> val (point h) u<=S (width h k).
Proof. rewrite saturation. unfold leap. pose proof (high h k). tauto. Qed.

Theorem overlap h k u v : repair h k u -> repair h k v ->
  exists xs, val xs u<>val xs (MarkerWorld.base h k) /\
    val xs v<>val xs (MarkerWorld.base h k).
Proof.
  rewrite !probe. pose proof (@open_at h k _ (full_unit h)).
  intros. exists (point h). lia.
Qed.

Print Assumptions monotone.
Print Assumptions full.
Print Assumptions point_eq.
Print Assumptions unit.
Print Assumptions least.
Print Assumptions open_at.
Print Assumptions full_unit.
Print Assumptions high.
Print Assumptions saturation.
Print Assumptions probe.
Print Assumptions overlap.
