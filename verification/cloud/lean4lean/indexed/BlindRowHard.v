(** Adversaries for a fixed public output, one recursor, and even
    depth-one input expressions. Write M for the full maximum. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum OriginAxis OriginCollapse.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import ZeroFace ZeroFaceBlock.
From Joint Require Import ZeroFaceLive.
From Joint Require Import ZeroFaceTotal.
From Joint Require Import ZeroFaceExamples.
From Joint Require Import AxisPrefix.
From Joint Require Import AxisPrefixRow AxisPrefixOrigin AxisPrefixSpectrum
  AxisPrefixDetect AxisPrefixNormal HiddenModel HiddenCount HiddenBoard HiddenSolve UnaryBlind.
From Joint Require Import BlindRow BlindRowBlock BlindRowMachine HiddenLower HiddenWitness.

Definition target U := VLSucc (full U).
Definition hard U := VLIMax (target U) (full U).
Definition low U i := VLMax (full U) (VLIMax (target U) (omit U i)).
Definition high U i := VLMax (VLSucc VLZero) (low U i).

Lemma formed U : vlevel_wf U (full U) /\ depth (full U) = 0 /\ simple (full U) = true.
Proof. apply collect_scope. intros i m. apply in_seq in m. lia. Qed.

Lemma scopes U i :
  vlevel_wf U (target U) /\ peaks U (target U) /\
  vlevel_wf U (hard U) /\ depth (hard U) = 1 /\
  vlevel_wf U (low U i) /\ depth (low U i) = 1 /\
  vlevel_wf U (high U i) /\ depth (high U i) = 1.
Proof.
  destruct (formed U) as [w [d s]].
  destruct (@collect_scope U (others U i) ltac:(intros j m;apply others_spec in m;tauto))
    as [a [b _]]. fold (omit U i) in a,b.
  assert (p : peaks U (target U)).
  { apply (proj1 (detect (v:=target U) w)). apply (proj2 (eliminate (v:=target U) w)).
    exists (target U). repeat split;[exact w|exact s]. }
  unfold high,low,hard,target in *. cbn [vlevel_wf depth]. rewrite d,b. cbn. tauto.
Qed.

Lemma off U i xs : i < U -> ~single U i xs -> val xs (low U i) = val xs (hard U).
Proof.
  intros lt none. unfold low,hard,target. cbn [vlevel_eval]. unfold vlevel_imax_nat.
  destruct (val xs (omit U i)) eqn:e.
  - assert (val xs (full U) = 0).
    { rewrite (@full_split U i xs lt),e. pose proof (proj1 (omit_zero U i xs) e) as rest.
      destruct (Nat.eq_dec (nth i xs 0) 0);[lia|].
      exfalso. apply none. split;[lia|exact rest]. }
    rewrite H. reflexivity.
  - pose proof (@full_split U i xs lt). rewrite e in H.
    destruct (val xs (full U));cbn beta iota zeta;lia.
Qed.

Lemma axes U i j xs : i < U -> j < U -> single U j xs ->
  val xs (low U i) = val xs (high U i).
Proof.
  intros _ lt [pos _]. unfold high. cbn [vlevel_eval]. rewrite Nat.max_r;[reflexivity|].
  unfold low. cbn [vlevel_eval]. apply Nat.le_trans with (nth j xs 0);[lia|].
  apply Nat.le_trans with (val xs (full U));[apply collect_lower,in_seq;lia|apply Nat.le_max_l].
Qed.

Lemma hard_misses k : ~ at_number (env k (hard (S k)) (target (S k))) 2.
Proof.
  destruct (scopes (S k) 0) as (wv & _ & wu & _).
  intro yr. destruct (proj1 (rank_exact (valid_one wu wv) 2) yr 1 ltac:(lia))
    as (n & z & xs & [eq|[]] & lo & hi).
  injection eq as <- <-. unfold hard,target in lo,hi. cbn [vlevel_eval] in lo,hi.
  unfold vlevel_imax_nat in lo. destruct (val xs (full (S k)));lia.
Qed.

Lemma high_misses k i : ~ at_number (env k (high (S k) i) (target (S k))) 2.
Proof.
  destruct (scopes (S k) i) as (wv & _ & _ & _ & _ & _ & wu & _).
  intro yr. pose proof (no_start wu wv ltac:(unfold high;cbn [vlevel_eval];lia) yr). lia.
Qed.

Lemma low_hits k i : i < S k -> at_number (env k (low (S k) i) (target (S k))) 2.
Proof.
  intro hi. destruct (scopes (S k) i) as (wv & _ & _ & _ & wu & _).
  apply (proj2 (rank_exact (valid_one wu wv) 2)). intros b lt.
  exists nameF,(target (S k)),(ray i b). split;[now left|].
  assert (z : val (ray i b) (omit (S k) i) = 0).
  { apply omit_zero. intros j m ne. rewrite ray_at. destruct (Nat.eqb_spec j i);congruence. }
  unfold leap,low,target. cbn [vlevel_eval]. rewrite (@full_split (S k) i _ hi),z,ray_at,Nat.eqb_refl.
  unfold vlevel_imax_nat. lia.
Qed.

Print Assumptions formed.
Print Assumptions scopes.
Print Assumptions off.
Print Assumptions axes.
Print Assumptions hard_misses.
Print Assumptions high_misses.
Print Assumptions low_hits.
