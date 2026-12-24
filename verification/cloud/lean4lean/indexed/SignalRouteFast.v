(** Use a signal-only probe to avoid querying each outside base.
    With a positive signal singleton, no signal route can be free.
    Otherwise a missing outside axis is already a free side route.
    One all-ones reading bounds every route base. *)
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

From Joint Require Import SignalRoute.
From Joint Require SignalRouteTest.

Definition any_axis n u := exists i, i<n /\ val (axis i) u=0.
Definition free_line h k n u := exists i, i<n /\ route h k i u.

Lemma pair_zero h k j t u : j<k ->
  val (axis (h+k)) u=0 -> val (axis (h+j)) u=0 -> val (line h k j t) u=0.
Proof.
  intros lt stop off. apply ZeroFace.zero in stop as [origin no_signal].
  apply ZeroFace.zero in off as [_ no_side].
  apply ZeroFace.zero. split;[assumption|].
  intros i hit. specialize (no_signal i hit). specialize (no_side i hit).
  unfold axis in *. rewrite slot in no_signal,no_side. rewrite side by assumption.
  destruct (i=?h+j),(i=?h+k);lia.
Qed.

Lemma signal_on h k u : val [] u=0 -> 0<val (axis (h+k)) u -> ~routes h k u.
Proof.
  intros origin pos [j [le free]].
  pose proof (proj1 (@obligate u (h+k) origin) pos) as pay.
  unfold route in free. set (m:=val (line h k j 0) u) in free. cbv zeta in free.
  specialize (pay (line h k j (S m))). rewrite endpt in pay. lia.
Qed.

Lemma signal_off h k u : val (axis (h+k)) u=0 ->
  (axes h k u \/ routes h k u <-> any_axis h u \/ free_line h k (S k) u).
Proof.
  intro off. split.
  - intros [[i [small zero]]|[j [le free]]];[|right;exists j;split;[lia|assumption]].
    destruct (lt_dec i h) as [lt|ge];[left;now exists i|].
    right. exists (i-h). split;[lia|]. unfold route. cbv zeta.
    assert (miss : val (axis (h+(i-h))) u=0) by (replace (h+(i-h)) with i by lia;assumption).
    rewrite (@pair_zero h k (i-h) _ u ltac:(lia) off miss). lia.
  - intros [[i [lt zero]]|[j [lt free]]];[left;exists i|right;exists j];split;auto;lia.
Qed.

Definition ceiling h k u := val (repeat 1 (width h k)) u.

Lemma bound h k u i : val (line h k i 0) u<=ceiling h k u.
Proof.
  unfold ceiling. apply GuardLimit.monotone. intro j.
  destruct (lt_dec j (width h k)) as [lt|ge].
  - assert (b : j<length (repeat 1 (width h k))) by now rewrite repeat_length.
    rewrite (nth_indep _ _ 1 b),nth_repeat.
    destruct (lt_dec i k).
    + rewrite side by assumption. destruct (j=?h+i),(j=?h+k);lia.
    + unfold line. rewrite (proj2 (Nat.ltb_ge i k) ltac:(lia)),GuardSignal.blocks.
      destruct (j<?h),(j=?h+k);lia.
  - unfold width in ge. destruct (lt_dec i k).
    + rewrite side by assumption. destruct (Nat.eqb_spec j (h+i)),(j=?h+k);lia.
    + unfold line. rewrite (proj2 (Nat.ltb_ge i k) ltac:(lia)),GuardSignal.blocks.
      destruct (Nat.ltb_spec j h),(j=?h+k);lia.
Qed.

Fixpoint lines h k m n seen : machine n :=
  match n with
  | 0=>stop seen
  | S i=>query (line h k i (S m)) (fun z=>lines h k m i (seen || (z<=?m)))
  end.

Lemma lines_ok h k u n seen :
  run (lines h k (ceiling h k u) n seen) u=true <->
  seen=true \/ free_line h k n u.
Proof.
  unfold free_line. revert seen. induction n as [|i ih];intro seen.
  - cbn [lines run]. split;[auto|intros [yes|[j [lt _]]];[assumption|lia]].
  - cbn [lines run]. rewrite ih,orb_true_iff,Nat.leb_le.
    pose proof (@ray_test h k i u (S (ceiling h k u))
      ltac:(pose proof (bound h k u i);lia)) as test.
    split.
    + intros [[yes|hit]|[j [small free]]];[auto|right;exists i|right;exists j];split;[lia|apply test;lia|lia|assumption].
    + intros [yes|[j [small free]]];[auto|].
      destruct (Nat.eq_dec j i) as [->|ne];[left;right;apply test in free;lia|right;exists j;split;[lia|assumption]].
Qed.

Fixpoint check_axes n r (finish:bool->machine r) seen : machine (n+r) :=
  match n with
  | 0 => finish seen
  | S i => query (axis i) (fun z => check_axes i finish (seen || (z=?0)))
  end.

Lemma scan n r (finish:bool->machine r) u (P:Prop) :
  (forall seen, run (finish seen) u=true <-> seen=true \/ P) ->
  forall seen, run (check_axes n finish seen) u=true <-> seen=true \/ any_axis n u \/ P.
Proof.
  intros last. unfold any_axis. induction n as [|n ih];intro seen.
  - cbn [check_axes]. rewrite last. split;[tauto|intros [yes|[[i [small _]]|p]];auto;lia].
  - cbn [check_axes run]. rewrite ih,orb_true_iff,Nat.eqb_eq.
    split.
    + intros [[yes|zero]|[[i [lt hit]]|p]];try tauto.
      * right;left;exists n. split;auto.
      * right;left;exists i. split;[lia|auto].
    + intros [yes|[[i [lt hit]]|p]];try tauto.
      destruct (Nat.eq_dec i n) as [->|ne];[tauto|right;left;exists i;split;[lia|auto]].
Qed.

Definition disabled h k m :=
  check_axes h (lines h k m (S k)) false.
Definition enabled h k :=
  check_axes (h+k) (fun seen=>query [] (fun _=>query [] (fun _=>stop seen))) false.

Lemma disabled_ok h k u : val (axis (h+k)) u=0 ->
  (run (disabled h k (ceiling h k u)) u=true <-> axes h k u \/ routes h k u).
Proof.
  intro zero. unfold disabled. rewrite (@signal_off h k u zero).
  rewrite (@scan h _ _ u _ (@lines_ok h k u (S k))). intuition discriminate.
Qed.

Lemma enabled_ok h k u : val [] u=0 -> 0<val (axis (h+k)) u ->
  (run (enabled h k) u=true <-> axes h k u \/ routes h k u).
Proof.
  intros zero pos. pose proof (@signal_on h k u zero pos).
  unfold enabled. set (f:=fun seen=>query [] (fun _=>query [] (fun _=>stop seen))).
  assert (stop_ok : forall seen, run (f seen) u=true <-> seen=true \/ False)
    by (intro;unfold f;cbn [run];tauto).
  rewrite (@scan (h+k) 2 f u False stop_ok).
  unfold axes,any_axis in *. intuition discriminate.
Qed.

Theorem cost h k : exists a:machine (h+k+3), forall u,
  vlevel_wf (width h k) u -> val [] u=0 ->
  (run a u=true <-> escapes (fun _=>u) [(nameF,out h k)]).
Proof.
  assert (off : exists b:machine (h+k+2),forall u, val (axis (h+k)) u=0 ->
      (run b u=true <-> axes h k u \/ routes h k u)).
  { replace (h+k+2) with (S (h+S k)) by lia.
    exists (query (repeat 1 (width h k)) (disabled h k)).
    intros u z. exact (@disabled_ok h k u z). }
  destruct off as [b ok].
  replace (h+k+3) with (S (h+k+2)) by lia.
  exists (query (axis (h+k)) (fun z=>if z=?0 then b else enabled h k)).
  intros u wf zero. rewrite (@SignalRoute.exact h k u wf zero). cbn [run].
  destruct (Nat.eqb_spec (val (axis (h+k)) u) 0);[now apply ok|apply enabled_ok;auto;lia].
Qed.

Print Assumptions pair_zero.
Print Assumptions signal_on.
Print Assumptions signal_off.
Print Assumptions bound.
Print Assumptions lines_ok.
Print Assumptions scan.
Print Assumptions disabled_ok.
Print Assumptions enabled_ok.
Print Assumptions cost.
