(** With no marker, the top route is just the signal axis. *)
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
From Joint Require GuardDrop GuardSignal GuardLimit GuardRay.

From Joint Require Import SignalRoute SignalRouteBoard SignalRoutePay SignalRouteGame.
From Joint Require SignalRouteTest SignalRouteFast.

From Joint Require Import SignalRouteLower EscapeLock.

From Joint Require Import EscapePrice.

From Joint Require Import EscapeRow.

From Joint Require Import EscapePack.

From Joint Require Import EscapeQuiet EscapeLoud.

From Joint Require EscapeFork.
Import SignalRouteFast.


Definition optimum h k q :=
  (forall n (a:machine n),solves h k a -> q<=n) /\
  exists a:machine q,solves h k a.

Definition axes_only d := check_axes d stop false.

Lemma only d u : run (axes_only d) u=true <-> any_axis d u.
Proof.
  unfold axes_only. rewrite (@scan d 0 stop u False ltac:(intro;cbn;tauto)).
  intuition discriminate.
Qed.

Lemma none_needed k u : val [] u=0 ->
  (axes 0 k u \/ routes 0 k u <-> any_axis (S k) u).
Proof.
  intro zero. split.
  - intros [[i [lt off]]|free];[exists i;split;[lia|assumption]|].
    exists k. split;[lia|]. destruct (Nat.eq_dec (val (axis k) u) 0);[assumption|].
    exfalso. apply (@signal_on 0 k u zero);[cbn [Nat.add];lia|assumption].
  - intros [i [lt off]]. destruct (Nat.eq_dec i k) as [->|ne].
    + right. exists k. split;[lia|]. apply constant. intro t.
      rewrite !last. change (val (spike k t) u=val (spike k 0) u).
      destruct t;[reflexivity|]. rewrite (proj1 (@axis_test u k (S t) ltac:(lia)) off).
      rewrite <-zero at 1. apply ext. intro j. rewrite slot,nth_overflow by (cbn;lia).
      destruct (j=?k);reflexivity.
    + left. exists i. split;[lia|assumption].
Qed.

Lemma no_marker k : optimum 0 k (S k).
Proof.
  split.
  - intros n a ok.
    assert (test : forall u,vlevel_wf (S k) u -> val [] u=0 ->
      (run a u=true <-> any_axis (S k) u)).
    { intros u wf zero. rewrite (ok u wf zero),(@SignalRoute.exact 0 k _ wf zero).
      now apply none_needed. }
    assert (emp:val [] (peak (S k))=0).
    { apply Nat.le_0_r,peak_cap. intros;rewrite nth_overflow by (cbn;lia);lia. }
    assert (no:run a (peak (S k))<>true).
    { rewrite (test _ (proj1 (@SupportWeight.formed _ _ VLZero (le_n _) I)) emp).
      intros [j [lt off]]. pose proof (@peak_lower (S k) (axis j) j lt).
      unfold axis in *. rewrite slot,Nat.eqb_refl in H. lia. }
    unshelve refine (@HiddenCount.count (peak (S k)) (other (S k)) (S k) _ n a _).
    + intros i j xs il jl di dj. pose proof (proj1 (WinnerPeak.bounds (S k) i xs)).
      pose proof (proj1 (WinnerPeak.bounds (S k) j xs)).
      apply (@WinnerLower.unique (S k) i j xs);lia.
    + intros i il. assert (origin:val [] (other (S k) i)=0).
      { apply exclude. intros;rewrite nth_overflow by (cbn;lia);reflexivity. }
      assert (yes:run a (other (S k) i)=true).
      { apply (test _ (@WinnerPeak.scoped _ i _ (le_n _)) origin). exists i.
        split;[assumption|apply exclude]. intros j lt ne.
        unfold axis. rewrite slot,(proj2 (Nat.eqb_neq _ _) ne). reflexivity. }
      congruence.
  - replace (S k) with (S k+0) by lia. exists (axes_only (S k)).
    intros u wf zero. rewrite only,(@SignalRoute.exact 0 k u wf zero). symmetry.
    now apply none_needed.
Qed.

Print Assumptions only.
Print Assumptions none_needed.
Print Assumptions no_marker.
