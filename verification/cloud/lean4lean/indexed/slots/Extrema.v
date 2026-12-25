(** Free rows. Only the sum of body word lengths is charged.
    One external call is kept separate throughout. *)
From Stdlib Require Import List Bool Lia Arith NArith.
From LeanPort Require Import Syntax Checker WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView BottomSelf SeedTower ComposeData ComposeTable.
From Joint Require ComposeMax ComposeSwitch.
From Count Require Limits.
From Peel Require Hidden Family Prices.
From Slots Require Import Implement Peak.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma spent w gs : expense (w::gs)=expense gs+length w.
Proof. unfold expense. cbn [map fold_right]. lia. Qed.

Theorem limit gs j : nth j (scores gs) 0<=peak (expense gs).
Proof.
  induction gs as [|w gs ih] in j|-*.
  - now destruct j;apply Nat.le_0_l.
  - rewrite spent. cbn [scores].
    destruct (ComposeMax.appended (scores gs) (S (pay (scores gs) w)) j) as [-> | ->].
    + eapply Nat.le_trans;[apply ih|apply mono;lia].
    + destruct (ComposeMax.dominant (scores gs) w) as [i dom].
      eapply Nat.le_trans;[|apply step]. apply le_n_S.
      eapply Nat.le_trans;[exact dom|]. apply Nat.mul_le_mono_l,ih.
Qed.

Lemma budget gs v c : expense gs<=c -> pay (scores gs) v<=length v*peak c.
Proof.
  intros room. destruct (ComposeMax.dominant (scores gs) v) as [i dom].
  eapply Nat.le_trans;[exact dom|]. apply Nat.mul_le_mono_l.
  exact (Nat.le_trans _ _ _ (limit gs i) (mono room)).
Qed.

Theorem reach c : exists gs j,valid gs /\ j<length gs /\ expense gs=c /\
  Forall (fun w:word=>length w<=3) gs /\ pay (scores gs) [j]=peak c.
Proof.
  induction c as [c ih] using lt_wf_ind.
  destruct (optimal c) as [->|(i & k & eq & pos & cap & recurrence)].
  - exists [[]],0. repeat constructor.
  - destruct (ih i ltac:(lia)) as (gs & j & ok & lt & cost & small & hit).
    exists (repeat j k::gs),(length gs). split.
    + split;[|exact ok]. apply Forall_forall. intros x mem. apply repeat_spec in mem. now subst.
    + split;[cbn [length];lia|]. split;[rewrite spent,repeat_length;lia|].
      split;[constructor;[now rewrite repeat_length|assumption]|].
      exact (eq_trans (@Implement.row gs j k lt) (eq_trans (f_equal (fun x=>S (k*x)) hit) (eq_sym recurrence))).
Qed.

Theorem typed c : exists gs j ds,expense gs=c /\ Forall (fun w:word=>length w<=3) gs /\
  Family.instance gs j ds (peak c).
Proof.
  destruct (reach c) as (gs & j & ok & lt & cost & small & hit).
  destruct (@implement gs j ok lt) as [ds yes]. rewrite hit in yes. exists gs,j,ds. auto.
Qed.

Definition switch c := exists gs j ds d,expense gs<=c /\ Family.instance gs j ds d /\
  forall b, ComposeSwitch.switches (Hidden.rows (D b) gs) empty_context
    (calls [j] (body (ident b))).

Lemma caps gs j ds d c : expense gs<=c -> Family.instance gs j ds d -> d<=peak c.
Proof.
  intros room ok. rewrite <-(@paid _ _ _ _ ok). pose proof (@budget gs [j] c room) as le.
  cbn [length] in le. now rewrite Nat.mul_1_l in le.
Qed.

Lemma normal_limit c : normal_whnf_rounds<=peak c -> 30<=c.
Proof.
  intro bound. apply Nat.nlt_ge. intro less.
  assert (cap:peak c<=peak 29) by (apply mono;lia).
  pose proof Limits.normal_cost. pose proof Peak.below. lia.
Qed.

Lemma eager_limit c : eager_whnf_rounds<=peak c -> 37<=c.
Proof.
  intro bound. apply Nat.nlt_ge. intro less.
  assert (cap:peak c<=peak 36) by (apply mono;lia).
  pose proof Limits.eager_cost. pose proof Peak.under. lia.
Qed.

Theorem thirty c : switch c <-> 30<=c.
Proof.
  split.
  - intros (gs & j & ds & d & room & ok & every).
    pose proof (proj1 (@Prices.window _ _ _ _ (leaf 0) ok) (every (leaf 0))) as [low _].
    exact (@normal_limit c (Nat.le_trans _ _ _ low (@caps _ _ _ _ _ room ok))).
  - intro room. destruct (typed 30) as (gs & j & ds & bill & _ & ok).
    exists gs,j,ds,(peak 30). split;[lia|]. split;[assumption|]. intro b.
    apply (proj2 (@Prices.window _ _ _ _ b ok)).
    pose proof Limits.normal_cost. pose proof Limits.eager_cost. pose proof Peak.normal. lia.
Qed.

Theorem thirty_seven c :
  (exists gs j ds d,expense gs<=c /\ Family.instance gs j ds d /\ eager_whnf_rounds<=d)
  <-> 37<=c.
Proof.
  split.
  - intros (gs & j & ds & d & room & ok & low).
    exact (@eager_limit c (Nat.le_trans _ _ _ low (@caps _ _ _ _ _ room ok))).
  - intro room. destruct (typed 37) as (gs & j & ds & bill & _ & ok).
    exists gs,j,ds,(peak 37). split;[lia|]. split;[assumption|].
    pose proof Limits.eager_cost. pose proof Peak.eager. lia.
Qed.

Print Assumptions spent.
Print Assumptions limit.
Print Assumptions budget.
Print Assumptions reach.
Print Assumptions typed.
Print Assumptions caps.
Print Assumptions normal_limit.
Print Assumptions eager_limit.
Print Assumptions thirty.
Print Assumptions thirty_seven.
