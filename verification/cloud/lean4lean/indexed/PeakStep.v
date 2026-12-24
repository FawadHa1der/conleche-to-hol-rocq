(** Adjacent probes differ by one at the winner. A high probe is
    already known to exceed c on the output, so the corresponding
    low probe exceeds b, even when the low batch omitted it. *)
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

Local Abbreviation hi := PeakBatch.ask.
Local Abbreviation lo := GuardCover.readout.
Local Abbreviation last := PeakSpecial.last.
Local Abbreviation point := GuardLimit.point.

Lemma inside h k : incl (MarkerCount.tickets h k) (PeakCount.tickets h k).
Proof.
  intros [b [w i]] m. apply PeakCount.member. apply MarkerCount.listed in m.
  destruct b.
  - apply WindowExactCount.listed in m. unfold window in m. unfold PeakCount.live. tauto.
  - apply WinnerLower.label in m. tauto.
Qed.

Lemma line w i a j : 0<a ->
  PeakInterpolate.increment (nth j (focus w i a) 0) (nth j (focus w i (S a)) 0).
Proof.
  intro pos. induction w as [|b w ih].
  - destruct j;cbn;unfold PeakInterpolate.increment;lia.
  - cbn [focus]. destruct (lt_dec j (length w)).
    + rewrite !app_nth1 by (rewrite WinnerFocus.width;lia). exact ih.
    + rewrite !app_nth2 by (rewrite WinnerFocus.width;lia). rewrite !WinnerFocus.width.
      destruct (j-length w) as [|[|m]];destruct b,(length w=?i);
        unfold PeakInterpolate.increment;cbn;lia.
Qed.

Lemma near h k t u : In t (PeakCount.tickets h k) ->
  val (hi h k t) u<=S (val (lo h k t) u).
Proof.
  destruct t as [b [w i]]. intro mem. apply PeakCount.member in mem.
  assert (bound : weight w<bcut h k).
  { pose proof (proj1 (SupportWeight.sizes w)). unfold width in *. destruct b;lia. }
  unfold hi,lo,GuardFocus.probe. cbn [fst snd]. rewrite !app_nil_r.
  replace (ccut h k - weight w) with (S (bcut h k - weight w)) by lia.
  apply PeakInterpolate.step. intro j. apply line. lia.
Qed.

Lemma high h k t : In t (PeakCount.tickets h k) -> ccut h k<val (hi h k t) (out h k).
Proof. intro m. exact (proj2 (PeakRepair.repair m)). Qed.

Lemma low h k t : In t (PeakCount.tickets h k) -> bcut h k<val (lo h k t) (out h k).
Proof. intro m. pose proof (high m). pose proof (@near h k t (out h k) m). lia. Qed.

Theorem shortcut h k u : 0<h ->
  (val (last h k) u<=bcut h k <->
   val (point h) u<=bcut h k /\ val (hi h k (PeakSpecial.final h)) u<=ccut h k).
Proof.
  intro pos. pose proof (@PeakSpecial.interp h k pos) as path.
  pose proof (@PeakInterpolate.strict u _ _ _ path) as strict.
  pose proof (@GuardLimit.monotone u (point h) (last h k) (fun i=>proj1 (path i))) as le.
  pose proof (@near h k _ u (proj1 (@PeakSpecial.listed h k pos))) as up.
  change (val (hi h k (PeakSpecial.final h)) u<=S (val (last h k) u)) in up.
  split;[intro ok;split;lia|]. intros [a b]. destruct (le_dec (val (last h k) u) (bcut h k)).
  - assumption.
  - specialize (strict ltac:(lia)). lia.
Qed.

Print Assumptions inside.
Print Assumptions line.
Print Assumptions near.
Print Assumptions high.
Print Assumptions low.
Print Assumptions shortcut.
