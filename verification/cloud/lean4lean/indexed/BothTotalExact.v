(** The exact cost of joint total collapse. Simultaneously optimal
    calls and coordinate heights, with no successor-depth promise. *)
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
From Joint Require Import BothTotal BothTotalLower.

Definition tall c := VLMax (strat_numeral c) (VLParam 0).

Lemma tall_spec k c : vlevel_wf (S k) (tall c) /\ peaks (S k) (tall c) /\
  val [] (tall c) = c /\ collapsed (env k VLZero (tall c)).
Proof.
  destruct (constant k c) as [wf _].
  assert (w : vlevel_wf (S k) (tall c)) by exact (conj wf (Nat.lt_0_succ _)).
  assert (p : peaks (S k) (tall c)).
  { apply (@peak (S k) (tall c) w).
    unfold tall. cbn [plain]. rewrite andb_true_r. induction c;cbn;auto. }
  split;[exact w|]. split;[exact p|]. split.
  - unfold tall. cbn [vlevel_eval nth]. rewrite strat_numeral_eval. lia.
  - apply (proj2 (@witness k VLZero (tall c) I w p)). exists 0.
    split;[lia|]. split;[reflexivity|]. unfold tall. cbn [live]. now rewrite orb_true_r.
Qed.

Lemma bounded n (t:strategy n) c h :
  h <= c -> within t VLZero (strat_numeral c) h ->
  result t VLZero (strat_numeral c) = result t VLZero (tall c).
Proof.
  intro cap. induction t as [b|n xs f ih|n xs f ih];[reflexivity| |].
  - intros [_ go]. exact (ih _ go).
  - intros [small go]. cbn [result]. specialize (small 0).
    assert (eq : val xs (tall c) = val xs (strat_numeral c)).
    { unfold tall. cbn [vlevel_eval]. rewrite strat_numeral_eval. lia. }
    rewrite eq. exact (ih _ go).
Qed.

Theorem height_lower k n (t:strategy n) H :
  BothTotal.solves k t -> height_ok k t H -> forall c, S c <= H c.
Proof.
  intros good cap c. destruct (Nat.le_gt_cases (S c) (H c));[assumption|].
  destruct (tall_spec k c) as (w & p & _ & yes).
  destruct (constant k c) as [wf reg].
  pose proof (cap VLZero _ I wf reg) as low. rewrite strat_numeral_eval in low.
  pose proof (@bounded n t c (H c) ltac:(lia) low) as eq.
  exfalso. apply (@no_constant k VLZero c I). apply (proj1 (good VLZero _ I wf reg)).
  rewrite eq. exact (proj2 (good VLZero _ I w p) yes).
Qed.

Theorem joint k n H :
  ((exists t:strategy n, BothTotal.solves k t /\ height_ok k t H) <->
   S k + 2 <= n /\ forall c, S c <= H c).
Proof.
  split.
  - intros [t [good cap]]. split.
    + exact (@BothTotalLower.lower k n t good).
    + exact (@height_lower k n t H good cap).
  - intros [budget ceiling]. induction budget as [|n le ih].
    + exists (BothTotal.gather (S k) conclude). exact (conj (@BothTotal.upper k) (@BothTotal.height k H ceiling)).
    + destruct ih as [t [good cap]]. exists (ask_input [] (fun _ => t)).
      split;[exact good|]. intros u v wu wv reg. split.
      * intros [|i];cbn;lia.
      * exact (cap u v wu wv reg).
Qed.

Definition promise U v :=
  vlevel_wf U v /\ exists w, vlevel_wf U w /\ simple w = true /\ vlevel_equiv v w.

Lemma equivalence U v : promise U v <-> vlevel_wf U v /\ peaks U v.
Proof.
  unfold promise. split;intros [wf valid];split;[assumption| |assumption|].
  - exact (proj1 (detect wf) (proj2 (eliminate wf) valid)).
  - exact (proj1 (eliminate wf) (proj2 (detect wf) valid)).
Qed.

Theorem cost k n H :
  ((exists t:strategy n, forall u v, vlevel_wf (S k) u -> promise (S k) v ->
     (result t u v = true <-> collapsed (env k u v)) /\ within t u v (H (val [] v))) <->
    S k + 2 <= n /\ forall c, S c <= H c).
Proof.
  rewrite <- joint. split.
  - intros [t ok]. exists t. split;intros u v wu wv p.
    + exact (proj1 (ok u v wu (proj2 (equivalence _ _) (conj wv p)))).
    + exact (proj2 (ok u v wu (proj2 (equivalence _ _) (conj wv p)))).
  - intros [t [good cap]]. exists t. intros u v wu pr.
    apply equivalence in pr as [wv p]. exact (conj (good u v wu wv p) (cap u v wu wv p)).
Qed.

Corollary no_ceiling k n h (t:strategy n) :
  BothTotal.solves k t -> ~height_ok k t (fun _ => h).
Proof.
  intros good cap. pose proof (@height_lower k n t _ good cap h). lia.
Qed.

Print Assumptions tall_spec.
Print Assumptions bounded.
Print Assumptions height_lower.
Print Assumptions joint.
Print Assumptions equivalence.
Print Assumptions cost.
Print Assumptions no_ceiling.
