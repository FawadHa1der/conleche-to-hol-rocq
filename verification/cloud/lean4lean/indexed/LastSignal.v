(** Each raised edit still gets the early hit with a missing marker.
    The full-marker line remains free above the new price. *)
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

From Joint Require Import LastPrice.


Lemma live_axis h k t i : i<h+k -> forall C,
  0<val (axis i) (lift h C (edit h k t)).
Proof.
  intros lt C. unfold lift. cbn [vlevel_eval]. destruct (lt_dec i h).
  - pose proof (@peak_lower h (axis i) i l) as le. pose proof (marker h k t (axis i)).
    unfold axis in *. rewrite slot,Nat.eqb_refl in le. lia.
  - pose proof (@outer_lower h k (axis i) (i-h) ltac:(lia)) as le.
    replace (h+(i-h)) with i in le by lia.
    assert (pos:0<val (axis i) (outside h k)) by
      (unfold axis in *;rewrite slot,Nat.eqb_refl in le;lia).
    pose proof (@due h k t _ pos). pose proof (@outside_le h k (width h k) (axis i) ltac:(unfold width;lia)). lia.
Qed.

Lemma pays_all h k t C j s : j<=k ->
  s<=val (line h k j s) (block h k (lift h C (edit h k t))).
Proof.
  intro le. set (x:=line h k j s).
  assert (read:nth (h+k) x 0=s) by apply endpt.
  unfold block,lift. cbn [vlevel_eval].
  destruct (Nat.eq_dec j k) as [->|ne].
  - assert (all:full h x).
    { apply GuardLimit.full. intros i lt. unfold x. rewrite last,GuardSignal.blocks.
      destruct (Nat.ltb_spec i h);lia. }
    pose proof (proj1 (proj1 (SupportWeight.signal h x (VLParam (h+k))) all)).
    cbn [vlevel_eval] in H. lia.
  - assert (pos:0<val x (outside h k)).
    { pose proof (@outer_lower h k x j ltac:(lia)) as hit. unfold x in hit.
      rewrite side,Nat.eqb_refl in hit by lia. exact hit. }
    pose proof (@due h k t _ pos). pose proof (@peak_lower (width h k) x (h+k) ltac:(unfold width;lia)).
    lia.
Qed.

Lemma sealed h k t C : In t (list_all h k) ->
  let u:=block h k (lift h C (edit h k t)) in
  vlevel_wf (width h k) u /\ ~total h k u.
Proof.
  intro m. cbv zeta.
  assert (sc:vlevel_wf (width h k) (block h k (lift h C (edit h k t)))).
  { split;[now apply LastPrice.wf|].
    exact (proj2 (proj2 (@SupportWeight.formed (width h k) h (VLParam (h+k))
      ltac:(unfold width;lia) ltac:(cbn;unfold width;lia)))). }
  split;[assumption|]. rewrite (@FilterHit.classify _ _ _ sc).
  intros [_ [_ [_ [[i [lt off]]|[j [le free]]]]]].
  - pose proof (@live_axis h k t i lt C). unfold block in off. cbn [vlevel_eval] in off. lia.
  - unfold route in free. cbv zeta in free. set (b:=val (line h k j 0) (block h k (lift h C (edit h k t)))) in free.
    pose proof (@pays_all h k t C j (S b) le). lia.
Qed.

Lemma line_free h k t C : ccut h k<=C -> route h k k (lift h C (edit h k t)).
Proof.
  intro price. apply constant.
  assert (flat:forall s,val (line h k k s) (lift h C (edit h k t))=C).
  { intro s. set (x:=line h k k s).
    assert (all:full h x).
    { apply GuardLimit.full. intros i lt. unfold x. rewrite last,GuardSignal.blocks.
      destruct (Nat.ltb_spec i h);lia. }
    pose proof (@LastPrice.top h k t C x all).
    pose proof (MarkerModel.below h k t x).
    assert (hi:val x (ref h k)<=ccut h k) by (unfold x;rewrite last;apply GuardSignal.ray_cap).
    pose proof (WindowGuard.cap h x (strat_numeral C)) as hf. rewrite strat_numeral_eval in hf.
    pose proof (marker h k t x). unfold lift in *. cbn [vlevel_eval] in *. lia. }
  intro s. now rewrite !flat.
Qed.

Theorem positive h k t C : 0<h -> ccut h k<=C -> In t (list_all h k) ->
  total h k (lift h C (edit h k t)).
Proof.
  intros pos price m. pose proof (@LastPrice.wf h k t C m) as sc.
  rewrite (@FilterHit.classify _ _ _ sc). split;[now apply masked|].
  destruct (@MarkerLower.repair h k t m) as (x & early).
  assert (seen:sees h k t x).
  { intro eq. apply (@MarkerWorld.misses h k x). unfold leap. rewrite <-eq. exact early. }
  pose proof (GuardDrop.missing m seen) as absent.
  assert (hit0:leap (lift h C (edit h k t)) (out h k) (bcut h k) x).
  { unfold leap,lift. rewrite stable by assumption. exact early. }
  split;[now exists x|]. split.
  - exists (map (raise 1) x). now apply grow.
  - right. exists k. split;[lia|now apply line_free].
Qed.

Lemma negative h k C : 0<h ->
  vlevel_wf (width h k) (lift h C (ref h k)) /\ ~total h k (lift h C (ref h k)).
Proof.
  intro pos. assert (sc:vlevel_wf (width h k) (lift h C (ref h k))).
  { split;[exact (proj1 (MarkerWorld.formed_all h k [] 0))|].
    exact (proj2 (proj2 (@SupportWeight.formed (width h k) h _ ltac:(unfold width;lia)
      (vlevel_wf_mono _ (Nat.le_0_l _) (strat_numeral_wf C))))). }
  split;[assumption|]. rewrite (@FilterHit.classify _ _ _ sc).
  intros [_ [[x [le hi]] _]]. apply (@MarkerWorld.misses h k x).
  unfold lift in le. cbn [vlevel_eval] in le. split;[lia|assumption].
Qed.

Print Assumptions live_axis.
Print Assumptions pays_all.
Print Assumptions sealed.
Print Assumptions line_free.
Print Assumptions positive.
Print Assumptions negative.
