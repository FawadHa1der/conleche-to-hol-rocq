(** A promise enclosing every member of the adaptive lower-bound
    game. Both sides may vary simultaneously. *)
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
Local Abbreviation amount := MarkerSplit.charge.
Local Abbreviation goal := WindowExactLower.goal.

From Joint Require MarkerLower.
From Joint Require GuardDrop GuardBound GuardCover GuardLimit GuardBudget GuardRaise.

From Joint Require Import OutputWorld.
From Joint Require OutputBudget.

From Joint Require Import OutputDetect.
From Joint Require GuardSignal GuardRay OutputCover.

Definition small h k z := vlevel_wf (width h k) z /\
  forall xs, val xs z<=S (val xs (base h k)).

Definition member h k u v :=
  (u=base h k /\ v=out h k) \/
  exists a z, steady h k a /\ small h k z /\
    (u=a \/ u=GuardRaise.shift a) /\ (v=improved h k z \/ v=erased h k z).

Definition solves h k n (t:strategy n) :=
  forall u v, member h k u v -> (result t u v=true <-> collapsed (env (h+k) u v)).

Definition price h k := amount h k + (2*(2^h-1)*(2^k-1)+(2^h-2)) + 3.

Definition cut h k u v := exists xs, leap u v (S (width h k)) xs.
Definition threshold h k := S (S (S (width h k))).
Definition ray h k := GuardSignal.ray h k (S (threshold h k)).
Definition answer h k u v :=
  val [] u=0 /\ threshold h k<val (ray h k) v /\
  (cut h k u (out h k) \/ cut h k (base h k) v).

Lemma high_out h k : threshold h k<val (ray h k) (out h k).
Proof.
  unfold ray. exact (proj2 (@GuardRay.escape h k VLZero (S (threshold h k)) (Nat.le_0_l _))).
Qed.

Lemma low_erased h k z : small h k z ->
  val (ray h k) (erased h k z)<=threshold h k.
Proof.
  intros [_ cap]. specialize (cap (ray h k)).
  pose proof (GuardSignal.ray_cap h k (S (threshold h k))) as bound. fold (ray h k) in bound.
  unfold erased. cbn [vlevel_eval]. rewrite cost. unfold threshold in *. lia.
Qed.

Lemma combine h k u z : steady h k u ->
  (cut h k u (improved h k z) <->
    cut h k u (out h k) \/ cut h k (base h k) (improved h k z)).
Proof.
  intros [_ [le _]]. unfold cut,leap,improved. cbn [vlevel_eval]. split.
  - intros [xs [lo hi]]. pose proof (pay h k xs) as bound. rewrite cost in bound.
    destruct (lt_dec (S (width h k)) (val xs (out h k))).
    + left. exists xs. auto.
    + right. exists xs. split;lia.
  - intros [[xs [lo hi]]|[xs [lo hi]]];specialize (le xs);exists xs;split;lia.
Qed.

Lemma necessary h k u v : vlevel_wf (width h k) u -> vlevel_wf (width h k) v ->
  collapsed (env (h+k) u v) -> cut h k u v.
Proof.
  intros wu wv. pose proof (@valid_one (h+k) _ _ wu wv) as ok.
  unfold env. rewrite (collapse_exact ok). unfold totalb. rewrite andb_true_iff,(all_spec ok).
  intros [yes _]. destruct (yes (S (width h k))) as (a & w & xs & [e|[]] & cut0).
  injection e as <- <-. now exists xs.
Qed.

Theorem criterion h k u v : 0<h -> member h k u v ->
  (collapsed (env (h+k) u v) <-> answer h k u v).
Proof.
  intros pos [[-> ->]|(a & z & stable0 & cap & [->| ->] & [->| ->])].
  - pose proof (proj1 (@MarkerLower.classify h k collapsed pos (or_introl eq_refl))) as no.
    assert (miss : ~cut h k (base h k) (out h k))
      by (intros [xs leap0];exact (@MarkerWorld.misses h k xs leap0)).
    unfold answer. tauto.
  - unfold answer. rewrite <-(@combine h k a z stable0).
    destruct stable0 as [wa [le _]]. destruct cap as [wz _]. split.
    + intro yes. split.
      * specialize (le []). rewrite (@MarkerWorld.low h k pos) in le. lia.
      * split;[unfold improved;cbn [vlevel_eval];pose proof (high_out h k);lia|].
        exact (@necessary h k a _ wa (proj1 (@edited h k _ wz)) yes).
    + intros [_ [_ witness]]. exact (@success h k a z pos wa wz le witness).
  - pose proof (@low_erased h k z cap).
    pose proof (@reject_high h k a z (proj1 stable0) (proj1 cap)
      (proj2 (proj2 (proj2 stable0))) (proj2 cap)).
    unfold answer. intuition lia.
  - pose proof (@reject_low h k a _ (proj1 stable0) (proj1 (@edited h k z (proj1 cap)))).
    unfold answer,GuardRaise.shift. cbn [vlevel_eval] in *. intuition lia.
  - pose proof (@reject_low h k a _ (proj1 stable0) (proj2 (@edited h k z (proj1 cap)))).
    unfold answer,GuardRaise.shift. cbn [vlevel_eval] in *. intuition lia.
Qed.

Print Assumptions high_out.
Print Assumptions low_erased.
Print Assumptions combine.
Print Assumptions necessary.
Print Assumptions criterion.
