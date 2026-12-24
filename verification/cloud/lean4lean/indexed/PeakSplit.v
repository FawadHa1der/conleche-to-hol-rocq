(** Split the high probes into a copy of the old tickets, the
    distinguished last winner, and a nonempty remainder including
    the independent pulse. No enumeration of query answers is needed. *)
(** The complete numerical spectrum has only four shapes. Escape
    remains a separate condition even when all numerical ranks hold. *)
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
From Joint Require GuardDrop GuardBound GuardCover GuardLimit GuardBudget GuardRaise
  GuardSignal GuardRank GuardRay GuardOrigin GuardRaised GuardBlock GuardFocus GuardMachine.
Local Abbreviation bcut h k := (S (width h k)).
Local Abbreviation ccut h k := (S (S (width h k))).
From Joint Require Import PeakCuts.

From Joint Require PeakCount PeakSpectrum.

From Joint Require PeakBatch.

From Joint Require Import PeakEdit.

From Joint Require PeakPack PeakRepair.

From Joint Require PeakLower SignalRouteFast.

From Joint Require PeakMachine PeakInterpolate PeakSpecial.

From Joint Require PeakStep PeakDecision.
Local Abbreviation hi := PeakBatch.ask.
Local Abbreviation lo := GuardCover.readout.
Local Abbreviation last := PeakSpecial.last.
Local Abbreviation point := GuardLimit.point.
Local Abbreviation final := PeakSpecial.final.
Local Abbreviation old := MarkerCount.tickets.
Local Abbreviation all := PeakCount.tickets.

Definition eqtag (x y:tag) : {x=y}+{x<>y}.
Proof. decide equality;[decide equality;[apply Nat.eq_dec|apply list_eq_dec,Bool.bool_dec]|apply Bool.bool_dec]. Defined.

Definition other h k := filter
  (fun t=>if in_dec eqtag t (final h::old h k) then false else true) (all h k).
Definition extra h k := PeakBatch.pulse h k :: map (hi h k) (other h k).

Lemma separate h k t : In t (other h k) <->
  In t (all h k) /\ ~In t (final h::old h k).
Proof.
  unfold other. rewrite filter_In. destruct (in_dec _ _ _);intuition discriminate.
Qed.

Lemma partition h k t : 0<h ->
  (In t (all h k) <-> In t ((final h::old h k)++other h k)).
Proof.
  intro pos. rewrite in_app_iff,separate.
  pose proof (@PeakSpecial.listed h k pos) as [ok _].
  destruct (in_dec eqtag t (final h::old h k)) as [[<-|m]|no].
  - split;[intros;left;now left|auto].
  - split;[intros;left;now right|intros;exact (@PeakStep.inside h k t m)].
  - tauto.
Qed.

Lemma size h k : 0<h ->
  length (old h k) + length (extra h k) + 1 = PeakLower.cost h k.
Proof.
  intro pos. set (xs:=(final h::old h k)++other h k).
  assert (nd : NoDup xs).
  { unfold xs. apply NoDup_app.
    - constructor;[exact (proj2 (@PeakSpecial.listed h k pos))|apply MarkerCount.distinct].
    - apply NoDup_filter,PeakCount.distinct.
    - intros t m others. apply separate in others. tauto. }
  assert (eq : length xs=length (all h k)).
  { apply Nat.le_antisymm.
    - apply NoDup_incl_length;[assumption|]. intros t m. now apply (@partition h k t pos).
    - apply NoDup_incl_length;[apply PeakCount.distinct|].
      intros t m. now apply (@partition h k t pos). }
  unfold xs in eq. rewrite length_app,length_cons,PeakCount.count in eq.
  unfold extra,PeakLower.cost. rewrite length_cons,length_map. lia.
Qed.

Print Assumptions partition.
Print Assumptions size.
