(** An exhaustive count, using binary counters to avoid building large
    unary numerals during computation. Also a sharp size boundary for
    the syntactic characterization in Small.v. *)
From Stdlib Require Import List Arith Lia NArith.
From LeanPort Require Import PatternConfluence.
From Joint Require Import Arrows Reduction WeakHead Observe Cost Enumerate Duplicators Small.
Import ListNotations Cost.Cost.
Set Implicit Arguments.
Unset Strict Implicit.

Definition total {A : Type} (xs:list A) := fold_left (fun n _ => N.succ n) xs 0%N.

Theorem total_length {A} (xs:list A) : total xs = N.of_nat (length xs).
Proof.
  assert (aux : forall n, fold_left (fun n _ => N.succ n) xs n =
    (n + N.of_nat (length xs))%N).
  { induction xs; intro n; cbn [fold_left length]; [now rewrite N.add_0_r|].
    now rewrite IHxs, Nat2N.inj_succ, N.add_succ_r, N.add_succ_l. }
  exact (aux 0%N).
Qed.

Definition in_bin n t :=
  match ticks 4 t with Some k => Nat.eqb k n | None => false end.
Definition bin n := filter (in_bin n) (inputs 11).

Theorem bin_spec n t : In t (bin n) <->
  Arrows.scoped 0 t /\ nodes t <= 11 /\ source_time t n /\ n <= 4.
Proof.
  unfold bin. rewrite filter_In, inputs_spec, <- ticks_exact. unfold in_bin.
  destruct (ticks 4 t) as [k|]; [rewrite Nat.eqb_eq|]; intuition congruence.
Qed.

Theorem bin_nodup n : NoDup (bin n).
Proof. apply NoDup_filter, inputs_nodup. Qed.

Theorem count_all : total (inputs 11) = 41272%N.
Proof. vm_compute. reflexivity. Qed.

Theorem count_bins :
  map (fun n => total (bin n)) [0;1;2;3;4] = [38438;2163;494;160;12]%N.
Proof. vm_compute. reflexivity. Qed.

Theorem small_invariant t : Arrows.scoped 0 t -> nodes t <= 11 ->
  (~ wh_halts t <-> perpetual t = true).
Proof.
  intros sc sz. split; [|apply perpetual_sound].
  intro no. destruct (small_classification sc sz) as [[e _]|[ne _]].
  - rewrite <- exception_list, filter_In in e. exact (proj2 e).
  - exact (False_rect _ (no (proj2 (small_iff sc sz) ne))).
Qed.

(** W has a lambda inside its body. The two-cycle D W, W W never
    enters the duplicator grammar under weak-head evaluation. *)
Definition W := lam tt (app dup (var 0)).
Definition outside := app dup W.

Lemma cycle_step x : x = outside \/ x = app W W ->
  perpetual x = false /\ exists y, wh_step x y /\ (y = outside \/ y = app W W).
Proof.
  intros [->| ->]; split; try reflexivity.
  - exists (app W W). split; [exact (wh_beta _ W)|now right].
  - exists outside. split; [exact (wh_beta (app dup (var 0)) W)|now left].
Qed.

Theorem beyond : Arrows.scoped 0 outside /\ nodes outside = 12 /\
  ~ wh_halts outside /\
  (forall y, VRTClosure wh_step outside y -> perpetual y = false).
Proof.
  assert (stable : forall y, VRTClosure wh_step outside y ->
    y = outside \/ y = app W W).
  { intros y r. induction r as [|x y _ ih s]; [now left|].
    destruct (proj2 (cycle_step ih)) as [u [step h]].
    now rewrite (CBN.determ s step). }
  split; [cbn; lia|]. split; [reflexivity|]. split.
  - intros [y [r nf]]. destruct (proj2 (cycle_step (stable y r))) as [z [s _]].
    exact (nf _ s).
  - intros y r. exact (proj1 (cycle_step (stable y r))).
Qed.

Theorem least_missed :
  forall k, (exists t, Arrows.scoped 0 t /\ nodes t <= k /\
    ~ wh_halts t /\ perpetual t = false) <-> 12 <= k.
Proof.
  intro k. split.
  - intros [t [sc [le [no miss]]]]. destruct (le_dec 12 k); [assumption|].
    pose proof (proj1 (small_invariant sc ltac:(lia)) no). congruence.
  - intro le. destruct beyond as [sc [sz [no _]]]. exists outside.
    split; [exact sc|]. split; [lia|]. split; [exact no|reflexivity].
Qed.

Print Assumptions total_length.
Print Assumptions bin_spec.
Print Assumptions bin_nodup.
Print Assumptions count_all.
Print Assumptions count_bins.
Print Assumptions small_invariant.
Print Assumptions cycle_step.
Print Assumptions beyond.
Print Assumptions least_missed.
