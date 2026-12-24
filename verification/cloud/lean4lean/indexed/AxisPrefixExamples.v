(** Clean outputs can lose numerical cuts when projected onto axes. *)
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
From Joint Require Import AxisPrefixRow.
From Joint Require Import AxisPrefixOrigin.
From Joint Require Import AxisPrefixSpectrum.

Definition both := VLMax x y.
Definition hidden := VLMax (VLSucc VLZero) (VLIMax (VLSucc x) y).
Definition inputs : ranks := fun _ => both.
Definition block1 : list entry := [(nameF,hidden)].

Lemma valid1 : valid inputs K block1.
Proof.
  split.
  - cbn. repeat constructor;cbn;intuition discriminate.
  - intros i v [eq|[]]. injection eq as <- <-. unfold inputs,K,both,hidden,x,y. cbn. lia.
Qed.

Example misses : leap both hidden 2 [2;1] /\
  forall i h, ~ leap both hidden 2 (ray i h).
Proof.
  split;[unfold leap;cbn;lia|].
  intros i h. unfold leap,both,hidden,x,y. cbn [vlevel_eval]. rewrite !ray_at.
  unfold vlevel_imax_nat. destruct i as [|[|i]],h;cbn;lia.
Qed.

Theorem clean_fails :
  cleanb inputs K block1 = true /\ plainb block1 = false /\
  frontier inputs block1 = 1 /\ runs inputs K block1 = false /\
  numerical (world inputs K block1) /\ ~ collapsed (world inputs K block1).
Proof.
  do 4 (split;[reflexivity|]). split.
  - apply (proj2 (numerical_iff valid1)),(proj2 (all_spec valid1)).
    intros [|b].
    + exists nameF,hidden,[]. split;[now left|]. unfold leap. cbn. lia.
    + exists nameF,hidden,[S b;1]. split;[now left|]. unfold leap. cbn. lia.
  - intro col. apply (proj1 (ZeroFaceTotal.exact valid1 eq_refl)) in col. discriminate.
Qed.

(** A growing coordinate need not be affordable at the frontier.
    The positive unit input distinguishes a jump hidden at the origin. *)
Definition wall := VLIMax (strat_numeral 4) x.
Definition walls : ranks := fun _ => wall.
Definition block2 : list entry := [(nameF,VLSucc x)].

Lemma valid2 : valid walls K block2.
Proof.
  split.
  - cbn. repeat constructor;cbn;intuition discriminate.
  - intros i v [eq|[]]. injection eq as <- <-. unfold walls,K,wall,x. cbn. auto.
Qed.

Example jump_cost :
  plainb block2 = true /\ rises wall (VLSucc x) 0 = true /\
  val (ray 0 1) wall = 4 /\ frontier walls block2 = 1 /\
  at_number (world walls K block2) 1 /\ ~ at_number (world walls K block2) 2.
Proof.
  do 4 (split;[reflexivity|]). split.
  - exact (origin_rank valid2).
  - rewrite (AxisPrefixSpectrum.rank valid2 (sufficient valid2 eq_refl)).
    intros [no|bad];[change (2 <= 1) in no;lia|discriminate].
Qed.

Print Assumptions valid1.
Print Assumptions misses.
Print Assumptions clean_fails.
Print Assumptions valid2.
Print Assumptions jump_cost.
