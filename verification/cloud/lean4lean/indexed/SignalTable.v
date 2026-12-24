(** A single fixed list at depth D simulates every adaptive decision.
    Use a cap D+1 in the report builder but retain the actual reply
    at the all-ones support. *)
(** A single adaptive dependency suffices for optimal identification.
    Ask all ones first, then submit the entire remaining batch without
    looking at any intermediate replies. *)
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
From Joint Require Import HiddenModel HiddenCount SupportLift SupportSurvey WinnerExact.
From Joint Require SupportMachine SupportSample.
From Joint Require Import WinnerHeight.
From Joint Require SupportCost.

From Joint Require WinnerHeightBatch SignalRoute PeakStatic.

Definition samples U D := WinnerHeightBatch.schedule U (S D).
Definition price_at U D replies :=
  WinnerExact.evaluate U (WinnerHeightBatch.supports U)
    (WinnerHeightBatch.reports U (WinnerHeightBatch.supports U) (S D) replies).

Lemma shape U D : length (samples U D)=WinnerExact.budget U /\
  bounded (S (S D)) (samples U D).
Proof.
  split.
  - unfold samples. rewrite WinnerHeightBatch.first. apply WinnerHeightBatch.length_exact.
  - apply (@WinnerHeight.monotone (ceiling_at U (S D)));[destruct U;cbn;lia|].
    apply WinnerHeightBatch.limit.
Qed.

Theorem recover U D u : vlevel_wf U u -> depth u<=D ->
  forall xs,price_at U D (PeakStatic.answer (samples U D) u) xs=val xs u.
Proof.
  intros wf cap xs.
  assert (low:ones U u<=S D).
  { unfold ones. assert (b:forall i,i<U -> nth i (repeat 1 U) 0<=1).
    { intros i lt. assert (len:i<length (repeat 1 U)) by now rewrite repeat_length.
      rewrite (nth_indep _ _ 1 len). now rewrite nth_repeat. }
    pose proof (@SignalRoute.upper U u (repeat 1 U) 1 wf b). lia. }
  unfold samples,PeakStatic.answer,price_at,WinnerHeightBatch.schedule.
  rewrite WinnerHeightBatch.records;[|exact wf| |exact low].
  - apply reconstruction;[assumption|]. destruct (SupportSample.covered U xs) as [s [m p]].
    exists s. exact (conj (proj1 (in_rev _ _) m) p).
  - intros y m. exact (proj2 (in_rev _ _) m).
Qed.

Fixpoint simulate n (a:machine n) (p:list nat->nat) : bool :=
  match a with
  | stop b=>b
  | query xs next=>simulate (next (p xs)) p
  end.

Theorem fixed U D n (a:machine n) : exists read:list nat->bool,
  forall u,vlevel_wf U u -> depth u<=D ->
  read (PeakStatic.answer (samples U D) u)=run a u.
Proof.
  exists (fun rs=>simulate a (price_at U D rs)).
  intros u wf cap. induction a as [b|n xs next ih];[reflexivity|].
  cbn [simulate run]. rewrite (@recover U D u wf cap xs). apply ih.
Qed.

Print Assumptions shape.
Print Assumptions recover.
Print Assumptions fixed.
