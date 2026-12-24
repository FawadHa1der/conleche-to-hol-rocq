(** With at least two parameters, recognition and collapse impose
    additive costs on one positive transcript. *)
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
From Joint Require Import BothTotal BothTotalLower BothTotalExact.
From Joint Require Import HiddenCap HiddenShift HiddenExtra JointTotal.

Lemma rejects U i : 2 <= U ->
  vlevel_wf U (competitor U i) /\ recognize U (competitor U i) = false.
Proof.
  intro two. destruct i as [|[|i]];cbn [competitor].
  - pose proof (@origin_spec U two). tauto.
  - pose proof (@pair_spec U two). tauto.
  - destruct (Nat.ltb_spec i U).
    + pose proof (@Mi_spec U i two H). tauto.
    + pose proof (@unit_spec U two). tauto.
Qed.

Theorem lower k n (t:strategy n) : 2 <= S k -> solves k t -> 2 * S k + 3 <= n.
Proof.
  intros two ok. set (U := S k).
  destruct (@F_spec U two) as (w & dep & yes).
  assert (all : forall i, i < U -> live (HiddenShift.F U) i = true).
  { intros i m. apply live_exact. intro xs. unfold HiddenShift.F. cbn [vlevel_eval].
    pose proof (@collect_lower (seq 0 U) xs i ltac:(apply in_seq;lia)). unfold full. lia. }
  destruct (@last k n t ok _ w (proj1 (detect w) yes) all) as (u & wu & hit & late).
  assert (charge : spent t u (HiddenShift.F U) + (U+3) <= n).
  { refine (@count n t u (HiddenShift.F U) (competitor U) (U+3) _ _).
    - intros i j xs a b x y.
      exact (@disjoint U i j xs a b (@locate U i xs two x) (@locate U j xs two y)).
    - intros i m. destruct (@rejects U i two) as [wi no].
      rewrite hit,(ok u _ wu wi). intros [good _].
      pose proof (proj2 (detect wi) good). congruence. }
  unfold U in *. lia.
Qed.

Theorem height_lower k n (t:strategy n) H :
  2 <= S k -> solves k t -> safe k t H -> forall c, S (S c) <= H c.
Proof.
  intros two ok cap c.
  destruct (@positive (S k) c 1 ltac:(lia)) as (w & _ & yes).
  destruct (@negative (S k) c 0 1 ltac:(lia) ltac:(lia) ltac:(lia)) as (wf & _ & no).
  assert (p : peaks (S k) (shift 1 c)) by exact (proj1 (detect w) yes).
  assert (hit : result t VLZero (shift 1 c) = true).
  { apply (proj2 (ok VLZero _ I w)). split;[exact p|].
    apply (proj2 (@witness k VLZero _ I w p)).
    exists 1. split;[lia|]. split;[reflexivity|].
    apply live_exact. intro xs. rewrite shift_eval. lia. }
  assert (diff : result t VLZero (veiled c 0 1) <> result t VLZero (shift 1 c)).
  { rewrite hit,(ok VLZero _ I wf). intros [bad _]. pose proof (proj2 (detect wf) bad). congruence. }
  destruct (separate diff) as [xs [m e]].
  pose proof (output_bound (cap VLZero _ I w) m 0) as le.
  rewrite shift_eval in le. cbn [nth Nat.add] in le.
  apply disagreement in e. lia.
Qed.

Print Assumptions rejects.
Print Assumptions lower.
Print Assumptions height_lower.
