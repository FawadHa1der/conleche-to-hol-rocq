(** A matching fixed batch over a larger class. At the origin, one
    question rejects *all* levels with a positive constant term. *)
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
From Joint Require GuardMachine GuardRaised.

Lemma must_start h k u P : goal h k P -> vlevel_wf (width h k) u ->
  P (env (h+k) u (out h k)) -> val [] u=0.
Proof.
  intros choice wf. unfold env.
  pose proof (@valid_one (h+k) u (out h k) wf
    (proj2 (proj2 (proj2 (formed_all h k [] 0))))) as ok.
  assert (start : crosses (fun _ => u) [(nameF,out h k)] 0 -> val [] u=0).
  { intros (n & v & xs & _ & lo & _).
    pose proof (@GuardLimit.monotone u [] xs ltac:(intros [|i];cbn;lia)). lia. }
  destruct choice as [->| ->];cbv beta.
  - rewrite (collapse_exact ok). unfold totalb.
    rewrite andb_true_iff,(all_spec ok). intros [yes _]. exact (start (yes 0)).
  - rewrite (rank_exact ok). intro yes. apply start,yes. lia.
Qed.

Definition test h k :=
  query [] (fun y =>
    GuardMachine.scan (if y=?0 then out h k else VLZero)
      (S (width h k)) (GuardCover.batch h k) false).

Theorem fixed h k u :
  transcript (test h k) u=[]::GuardCover.batch h k.
Proof. unfold test. cbn [transcript]. now rewrite GuardMachine.fixed. Qed.

Theorem exact h k P : 0<h -> goal h k P ->
  GuardRaised.solves h k P (test h k).
Proof.
  intros pos choice u [wf le]. unfold test. cbn [run].
  rewrite GuardMachine.scanned.
  destruct (Nat.eqb_spec (val [] u) 0) as [zero|positive].
  - rewrite (@GuardBound.criterion h k u P pos choice (conj wf (le zero))).
    rewrite GuardCover.sufficient. intuition discriminate.
  - split.
    + intros [bad|(xs & mem & _ & impossible)];[discriminate|].
      change (S (width h k)<0) in impossible. lia.
    + intro yes. exfalso. exact (positive (@must_start h k u P choice wf yes)).
Qed.

Theorem optimum h k P n : 0<h -> goal h k P ->
  ((exists a:machine n, GuardRaised.solves h k P a) <-> S (S (amount h k))<=n).
Proof.
  intros pos choice. split.
  - intros [a ok]. exact (@GuardRaised.necessary h k P n a pos choice ok).
  - rewrite <-GuardCover.size. intro le. induction le as [|n le [a ok]].
    + exists (test h k). now apply exact.
    + exists (query [] (fun _ => a)). exact ok.
Qed.

Print Assumptions must_start.
Print Assumptions fixed.
Print Assumptions exact.
Print Assumptions optimum.
