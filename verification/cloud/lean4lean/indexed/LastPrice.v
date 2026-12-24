(** Raise the full-marker floor without changing any price edit on
    a missing marker. Charging the signal on the full line then
    suppresses every escape. *)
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
From Joint Require PeakSplit PeakExact.
From Joint Require Import SignalRoute.

From Joint Require FilterCount.

From Joint Require FilterBudget.
Import SignalRouteFast.
Local Abbreviation point := GuardLimit.point.
Local Abbreviation total := PeakMachine.total.

From Joint Require Import FilterHit.

From Joint Require FilterLight FilterHeavy FilterTotal LastPath.
Local Abbreviation ref := MarkerWorld.base.
Local Abbreviation edit := MarkerModel.variant.
Local Abbreviation list_all := MarkerCount.tickets.


Definition full h x := code h x=repeat true h.
Definition lift h C u := VLMax u (gate h (strat_numeral C)).
Definition block h k u := VLMax u (gate h (VLParam (h+k))).

Lemma loses h k t x : val x (ref h k)<=S (val x (edit h k t)).
Proof.
  destruct t as [[] [w i]].
  - pose proof (MarkerRepair.one_unit (width h k) w i x).
    unfold edit,MarkerWorld.outer,ref,WindowWorld.change,WindowWorld.base,wrap.
    cbn [vlevel_eval]. unfold vlevel_imax_nat. destruct (val x (outside h k));lia.
  - pose proof (MarkerRepair.one_unit h w i x).
    unfold edit,MarkerWorld.inner,ref. cbn [vlevel_eval]. lia.
Qed.

Lemma marker h k t x : val x (peak h)<=val x (edit h k t).
Proof.
  pose proof (loses h k t x) as le. unfold ref in le. cbn [vlevel_eval] in le.
  destruct (Nat.eq_dec (val x (peak h)) 0);[lia|]. rewrite payment in le by lia. lia.
Qed.

Lemma due h k t x : 0<val x (outside h k) ->
  val x (peak (width h k))<=val x (edit h k t).
Proof.
  intro pos. pose proof (loses h k t x) as le.
  pose proof (@outside_le h k (width h k) x ltac:(unfold width;lia)).
  unfold ref,WindowWorld.base,wrap in le. cbn [vlevel_eval] in le.
  rewrite payment in le by lia. unfold vlevel_imax_nat in le. destruct (val x (outside h k));lia.
Qed.

Lemma stable h k t x z : ~full h x ->
  val x (VLMax (edit h k t) (gate h z))=val x (edit h k t).
Proof.
  intro missing. pose proof (marker h k t x).
  pose proof (proj2 (SupportWeight.signal h x z) missing). cbn [vlevel_eval]. lia.
Qed.

Lemma top h k t C x : full h x -> C<=val x (lift h C (edit h k t)).
Proof.
  intro all. pose proof (proj1 (proj1 (SupportWeight.signal h x (strat_numeral C)) all)).
  rewrite strat_numeral_eval in H. unfold lift. cbn [vlevel_eval]. lia.
Qed.

Lemma different h k t C x :
  val x (block h k (lift h C (edit h k t)))<>val x (lift h C (edit h k t)) ->
  full h x /\ C<nth (h+k) x 0.
Proof.
  intro ne. pose proof (marker h k t x).
  pose proof (WindowGuard.cap h x (VLParam (h+k))) as up. cbn [vlevel_eval] in up.
  unfold block in ne. cbn [vlevel_eval] in ne.
  assert (le:val x (edit h k t)<=val x (lift h C (edit h k t))) by apply Nat.le_max_l.
  assert (all:full h x).
  { unfold full. destruct (list_eq_dec Bool.bool_dec (code h x) (repeat true h));[assumption|].
    pose proof (proj2 (SupportWeight.signal h x (VLParam (h+k))) n). lia. }
  split;[assumption|]. pose proof (@top h k t C x all). lia.
Qed.

Lemma wf h k t C : In t (list_all h k) ->
  vlevel_wf (width h k) (lift h C (edit h k t)).
Proof.
  intro m. split;[apply MarkerModel.scoped;right;exists t;auto|].
  exact (proj2 (proj2 (@SupportWeight.formed (width h k) h _ ltac:(unfold width;lia)
    (vlevel_wf_mono _ (Nat.le_0_l _) (strat_numeral_wf C))))).
Qed.

Lemma masked h k t C : 0<h -> val [] (lift h C (edit h k t))=0.
Proof.
  intro pos. unfold lift. rewrite stable.
  - pose proof (MarkerModel.below h k t []). rewrite MarkerWorld.low in H by assumption. lia.
  - intro all. pose proof (proj1 (GuardLimit.full _ _) all 0 pos). cbn in H. lia.
Qed.

Print Assumptions loses.
Print Assumptions marker.
Print Assumptions due.
Print Assumptions stable.
Print Assumptions different.
Print Assumptions wf.
Print Assumptions masked.
