(** Sharp controls for the two promises. *)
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
From Joint Require Import BlindRow BlindRowBlock BlindRowMachine HiddenLower HiddenWitness
  BlindRowHard BlindRowExact.
From Joint Require Import BothTotal BothTotalLower BothTotalExact BothTotalCap BothTotalTrade.

(** A bound on the output origin is insufficient as a proxy for
    the semantic hypothesis. An imax guard can activate only after
    the row has advanced beyond zero. *)
Example missed :
  vlevel_wf 2 y /\ vlevel_wf 2 gated /\
  collapsed (env 1 y gated) /\
  result (BothTotal.gather 2 conclude) y gated = false /\
  result (short 2 1) y gated = false /\
  ~promise 2 gated.
Proof.
  destruct delayed as (_ & _ & _ & _ & all).
  change (collapsed (env 1 y gated)) in all.
  assert (wu : vlevel_wf 2 y) by (cbn;lia).
  assert (wv : vlevel_wf 2 gated) by (cbn;lia).
  split;[exact wu|]. split;[exact wv|]. split;[exact all|].
  split;[reflexivity|]. split;[reflexivity|].
  intro reg. apply equivalence in reg as [_ p].
  pose proof (proj2 (@BothTotal.upper 1 y gated wu wv p) all) as hit.
  discriminate.
Qed.

(** The short strategy can return a false positive when the promised
    upper bound on the origin is violated. *)
Example too_small D :
  promise 1 (strat_numeral (S D)) /\
  ~collapsed (env 0 VLZero (strat_numeral (S D))) /\
  result (short 1 D) VLZero (strat_numeral (S D)) = true /\
  result (BothTotal.gather 1 conclude) VLZero (strat_numeral (S D)) = false.
Proof.
  split;[apply equivalence;apply constant|].
  split;[exact (@no_constant 0 VLZero _ I)|]. split.
  - unfold short. rewrite BothTotalCap.answers. cbn [result].
    rewrite strat_numeral_eval. apply Nat.ltb_lt;lia.
  - destruct (constant 0 (S D)) as [w p].
    apply not_true_is_false. rewrite (@BothTotal.upper 0 VLZero _ I w p).
    exact (@no_constant 0 VLZero _ I).
Qed.

Example trade :
  ~ (exists t:strategy 3, restricted 1 3 t /\ capped 1 3 t S) /\
  (exists t:strategy 3, restricted 1 3 t /\ capped 1 3 t (fun _ => 4)) /\
  (exists t:strategy 4, restricted 1 3 t /\ capped 1 3 t S).
Proof.
  rewrite !BothTotalTrade.spectrum. split.
  - intros [[_ h]|[le _]];[specialize (h 0 ltac:(lia))|];lia.
  - split;[left|right];split;auto;lia.
Qed.

Print Assumptions missed.
Print Assumptions too_small.
Print Assumptions trade.
