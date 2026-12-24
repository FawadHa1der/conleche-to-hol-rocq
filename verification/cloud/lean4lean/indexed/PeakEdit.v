(** The signal is charged only when all markers are present. This
    preserves the zero set when the independent pulse is removed. *)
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

Definition wire h k := gate h (VLParam (h+k)).
Definition ref h k := VLMax (GuardDrop.drop h k) (wire h k).
Definition change h k (t:tag) :=
  let '(b,(w,i)):=t in
  VLMax (VLMax (VLIMax (if b then edit (width h k) w i else reference (width h k))
                       (outside h k))
               (if b then reference h else edit h w i)) (wire h k).

Lemma formed h k t :
  vlevel_wf (width h k) (ref h k) /\ vlevel_wf (width h k) (change h k t).
Proof.
  destruct t as [b [w i]].
  destruct (MarkerWorld.formed_all h k w i) as [[[[p a] _] r] [[[[e _] _] _] [[_ f] [[_ [_ wire_ok]] _]]]].
  split;[exact (conj (GuardDrop.scoped h k) wire_ok)|].
  destruct b.
  - exact (conj (conj (conj e a) r) wire_ok).
  - exact (conj (conj (conj p a) f) wire_ok).
Qed.

Lemma bound h k xs : val xs (ref h k)<=val xs (GuardBlock.block h k).
Proof.
  pose proof (WindowGuard.cap h xs (VLParam (h+k))) as s.
  pose proof (GuardDrop.covers h xs).
  unfold ref,GuardBlock.block,GuardDrop.drop,wire. cbn [vlevel_eval] in *. lia.
Qed.

Lemma below h k t xs : val xs (change h k t)<=val xs (ref h k).
Proof.
  destruct t as [[] [w i]];unfold change,ref,GuardDrop.drop;cbn [vlevel_eval].
  - pose proof (WinnerErase.falls (width h k) w i xs).
    unfold vlevel_imax_nat. destruct (val xs (outside h k));lia.
  - pose proof (WinnerErase.falls h w i xs). lia.
Qed.

Lemma misses h k : ~hit h k (ref h k) (ccut h k).
Proof.
  intros [xs [lo hi]]. destruct (@PeakBatch.cases h k xs hi) as [[all loud]|large].
  - pose proof (proj1 (proj1 (SupportWeight.signal h xs (VLParam (h+k))) all)) as bound.
    unfold ref,wire in lo. cbn [vlevel_eval] in lo,bound. lia.
  - unfold ref,GuardDrop.drop in lo. cbn [vlevel_eval] in lo.
    destruct (Nat.eqb_spec (val xs (outside h k)) 0);[lia|].
    unfold vlevel_imax_nat in lo. destruct (val xs (outside h k));lia.
Qed.

Lemma lower h k u : 0<h -> vlevel_wf (width h k) u ->
  (forall xs, val xs u<=val xs (ref h k)) -> hit h k u (ccut h k) -> top h k u.
Proof.
  intros pos wf le yes. apply (@top_iff h k u wf). split;[|assumption].
  apply (@GuardRank.reach h k u wf).
  destruct (proj1 (@GuardRank.reach h k _ (GuardBlock.scoped h k))
    (@GuardBlock.reached h k pos)) as [zero [xs [lo hi]]].
  split.
  - specialize (le []). pose proof (bound h k []). lia.
  - exists xs. split;[specialize (le xs);pose proof (bound h k xs);lia|exact hi].
Qed.

Lemma dropped h k : hit h k (GuardDrop.drop h k) (ccut h k).
Proof.
  exists (PeakBatch.pulse h k). split;[|apply PeakBatch.signal].
  eapply Nat.le_trans;[apply GuardDrop.below|apply GuardSignal.ray_cap].
Qed.

Lemma positive h k xs : 0<h -> 0<val xs (ref h k) -> 0<val xs (GuardDrop.drop h k).
Proof.
  intros pos live. unfold ref,wire,GuardDrop.drop in *. cbn [vlevel_eval] in *.
  pose proof (GuardDrop.covers h xs).
  destruct (list_eq_dec Bool.bool_dec (code h xs) (repeat true h)) as [all|ne].
  - pose proof (proj2 (proj1 (SupportWeight.signal h xs VLZero) all) pos). lia.
  - pose proof (proj2 (SupportWeight.signal h xs (VLParam (h+k))) ne). lia.
Qed.

Lemma unchanged h k t xs : 0<h -> 0<val xs (ref h k) -> 0<val xs (change h k t).
Proof.
  intros pos live. pose proof (@positive h k xs pos live) as on.
  destruct t as [[] [w i]];unfold change,GuardDrop.drop in *;cbn [vlevel_eval] in *.
  - unfold vlevel_imax_nat in *. destruct (val xs (outside h k));lia.
  - unfold reference,edit in *. cbn [vlevel_eval] in *.
    unfold vlevel_imax_nat in *. destruct (val xs (peak h));lia.
Qed.

Print Assumptions formed.
Print Assumptions bound.
Print Assumptions below.
Print Assumptions misses.
Print Assumptions lower.
Print Assumptions dropped.
Print Assumptions positive.
Print Assumptions unchanged.
