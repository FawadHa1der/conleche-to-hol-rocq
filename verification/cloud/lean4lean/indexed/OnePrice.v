From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum SupportWeight WinnerErase WinnerFocus WindowCount WindowGuard
  WindowWorld BlindRowMachine MarkerWorld PeakCuts HiddenModel HiddenCount
  SignalRoute FlatList.
From Joint Require PeakStatic PeakMachine RidgeGate FilterHit GuardDrop GuardLimit MarkerRepair.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation val := vlevel_eval.
Local Abbreviation total := PeakMachine.total.
Local Abbreviation low h k := (S (width h k)).
Local Abbreviation high h k := (S (S (width h k))).

From Joint Require DeepPoint DeepLower FlatPrice HeightPair SignalExact SignalCap MarkerSplit.
From Joint Require WinnerPeak WinnerCount PeakBatch DepthFloor SupportLadder PeakRepair.
From Joint Require Import WinnerPeak.

Local Abbreviation b h := (S (width h 1)).
Local Abbreviation c h := (S (S (width h 1))).
Local Abbreviation t h := (VLParam (h+1)).
Local Abbreviation y h := (outside h 1).
Local Abbreviation inc := DeepPoint.add.
Local Abbreviation full h := (repeat true h).
Local Abbreviation p h := (GuardLimit.point h).

From Joint Require Import OneBox.
Lemma price_pair h D qs read : 0<h -> c h<=D -> works h 1 D qs read ->
  exists x, In x qs /\ code h x=full h /\ nth (h+1) x 0<=D+nth 0 x 0 /\ val x (peak h)<=1.
Proof.
  intros pos deep ok.
  destruct (basic h 0) as (r & _ & l & s & _).
  pose proof (@form h (b h) _ _ r l) as wf.
  pose proof (@form h (b h) _ _ r s) as wg.
  assert (yes:total h 1 (box h (b h) (reference h) (lock h))).
  { apply close;auto using Nat.le_refl. exact (proj1 (capped h)). }
  assert (no:~total h 1 (box h (b h) (reference h) (seal h))).
  { intro bad. apply (@FilterHit.classify h 1 _ wg) in bad as (_ & (x & le & hi) & _).
    unfold box in le. cbn [vlevel_eval] in le. rewrite DeepPoint.raised in le.
    assert (off:val x (y h)=0) by (unfold vlevel_imax_nat in le;destruct (val x (y h));lia).
    destruct (list_eq_dec Bool.bool_dec (code h x) (full h)) as [all|miss].
    - pose proof (proj1 (proj1 (SupportWeight.signal h x (seal h)) all)) as bound.
      unfold seal in bound at 1. cbn [vlevel_eval] in bound. rewrite strat_numeral_eval in bound. lia.
    - rewrite (@PeakCuts.part h 1 x miss) in hi. unfold GuardDrop.drop in hi.
      cbn [vlevel_eval] in hi. rewrite off in hi. cbn [vlevel_imax_nat] in hi. lia. }
  assert (dp:depth (lock h)<=c h).
  { unfold lock. cbn [depth]. rewrite DeepPoint.height,peak0. lia. }
  destruct (@DeepLower.distinguish h 1 D qs read _ _ ok wf wg
    ltac:(eapply Nat.le_trans;[apply height|exact deep];auto;rewrite price;unfold width;lia)
    ltac:(eapply Nat.le_trans;[apply height|exact deep];try lia;[rewrite price;unfold width;lia|
        unfold seal;cbn [depth];rewrite numeral;lia]) yes no) as (x & mem & diff).
  exists x. split;[assumption|].
  unfold box in diff. cbn [vlevel_eval] in diff.
  assert (all:code h x=full h).
  { destruct (list_eq_dec Bool.bool_dec (code h x) (full h)) as [ok'|miss];[exact ok'|].
    rewrite (@WindowGuard.closed h x (lock h) (seal h) miss) in diff;contradiction. }
  split;[exact all|].
  assert (lt:val x (lock h)<c h).
  { apply Nat.nle_gt. intro le.
    assert (eq:val x (gate h (lock h))=val x (gate h (seal h))).
    { pose proof (WindowGuard.cap h x (lock h)).
      pose proof (WindowGuard.cap h x (seal h)).
      pose proof (proj1 (proj1 (SupportWeight.signal h x (seal h)) all)).
      pose proof (proj1 (proj1 (SupportWeight.signal h x (lock h)) all)).
      assert (v:val x (seal h)=val x (lock h)).
      { unfold seal. cbn [vlevel_eval]. rewrite strat_numeral_eval. lia. }
      assert (q:val x (peak h)<=val x (lock h)).
      { unfold lock. cbn [vlevel_eval]. rewrite DeepPoint.raised. lia. }
      lia. }
    congruence. }
  unfold lock in lt. cbn [vlevel_eval] in lt. rewrite DeepPoint.raised in lt. lia.
Qed.

Print Assumptions price_pair.
