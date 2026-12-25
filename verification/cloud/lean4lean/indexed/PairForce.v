(** A single negative input forcing the surviving high tickets,
    even on a fully adaptive path. Use the outside cover on every
    ordinary edit, every inner edit and the missing-signal repair. *)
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
Local Unset Lia Cache.
From Joint Require Import SignalRoute FlatList.
From Joint Require SignalRouteGame PeakEdit PeakPack PeakRepair PeakBatch PeakCount PeakMachine
  FilterHit DeepLower DeepPoint DepthFloor OutsideLow.
From Joint Require OutsideHigh FilterBudget FilterCount DepthTotal.
Local Abbreviation total := PeakMachine.total.
Local Abbreviation short := FilterBudget.short.

Definition hard h k j := OutsideHigh.cover h k j (PeakEdit.ref h k).
Section Fixed.
Variables (h k j:nat).
Hypotheses (pos:0<h) (lt:j<k).
Local Abbreviation cover := (OutsideHigh.cover h k j).
Local Abbreviation ref := (PeakEdit.ref h k).
Local Abbreviation change := (PeakEdit.change h k).
Local Abbreviation c := (ccut h k).
Local Abbreviation z := (h+j).

Lemma quiet u xs : val xs (outside h k)=0 -> val xs (peak h)<=c -> val xs u<=c ->
  val xs (cover u)<=c.
Proof.
  intros off top le. pose proof (@outer_lower h k xs j lt).
  assert (zero:nth z xs 0=0) by lia.
  assert (sm:val xs (other (h+k) z)<=val xs (peak h)).
  { rewrite GuardSignal.outside_zero in off.
    pose proof (proj1 (bounds (h+k) z xs)).
    assert (cap:val xs (peak (h+k))<=val xs (peak h)).
    { apply peak_cap. intros n below. destruct (lt_dec n h).
      - now apply peak_lower.
      - rewrite off by lia. lia. }
    lia. }
  unfold OutsideHigh.cover. cbn [vlevel_eval]. rewrite off,zero.
  destruct (val xs (other (h+k) z));cbn [vlevel_imax_nat];lia.
Qed.

Lemma paid t : In t (short h k j) -> hit h k (cover (change t)) c.
Proof.
  intro mem. apply filter_In in mem as [mem keep]. destruct t as [[|] [w i]].
  - apply (@OutsideHigh.high h k j pos lt w i mem).
    unfold FilterBudget.keep in keep. cbn [fst snd andb] in keep.
    intro active. apply FilterCount.here in active. now rewrite active in keep.
  - exists (PeakBatch.ask h k (false,(w,i))). destruct (@PeakRepair.repair h k _ mem) as [price loud].
    split;[|exact loud]. apply PeakCount.member in mem as [len win].
    destruct (@PeakRepair.paid h c w i ltac:(unfold width;lia) len win)
      as [size [_ [_ [_ top]]]].
    apply quiet;[apply MarkerRepair.short;unfold PeakBatch.ask;cbn [fst snd];lia|exact top|exact price].
Qed.

Lemma pulse : hit h k (cover (GuardDrop.drop h k)) c.
Proof.
  exists (PeakBatch.pulse h k). split;[|apply PeakBatch.signal].
  apply quiet.
  - apply GuardSignal.outside_zero. intros i span. unfold PeakBatch.pulse. rewrite GuardSignal.blocks.
    destruct (Nat.ltb_spec i h),(Nat.eqb_spec i (h+k));lia.
  - apply peak_cap. intros i span. unfold PeakBatch.pulse. rewrite GuardSignal.blocks.
    destruct (Nat.ltb_spec i h);lia.
  - eapply Nat.le_trans;[apply GuardDrop.below|apply GuardSignal.ray_cap].
Qed.

Lemma accepts u : vlevel_wf (width h k) u -> (forall x,val x u<=val x ref) ->
  hit h k (cover u) c -> total h k (cover u).
Proof.
  intros wf under high. apply (@FilterHit.classify h k _ (@OutsideHigh.formed h k j pos lt u wf)).
  assert (pay:forall xs,val xs (outside h k)=0 ->
    val xs (cover u)<=val xs (GuardBlock.block h k)).
  { intros xs off. eapply Nat.le_trans;[exact (@OutsideHigh.no_outside h k j pos lt u xs off (under xs))|].
    apply PeakEdit.bound. }
  split.
  - pose proof (pay [] (@MarkerRepair.short h k [] ltac:(cbn;lia))).
    pose proof (@GuardBlock.floor h k pos). lia.
  - split.
    + exists (GuardLimit.point h).
      destruct (GuardDrop.repair h k) as [lo hi]. split;[|assumption].
      assert (len:length (GuardLimit.point h)=h) by (rewrite GuardLimit.point_eq,repeat_length;reflexivity).
      eapply Nat.le_trans;[apply pay,MarkerRepair.short;lia|].
      unfold GuardBlock.block. cbn [vlevel_eval]. rewrite nth_overflow by lia. lia.
    + split;[assumption|]. right. exists j. split;[lia|exact (@OutsideHigh.free h k j pos lt u)].
Qed.

Variables (D n:nat) (a:machine n).
Hypotheses (deep:c<=D) (correct:DepthTotal.bounded h k D a).
Local Abbreviation path := (GuardBudget.probes a (hard h k j)).

Lemma reject : run a (hard h k j)<>true.
Proof.
  pose proof (@OutsideHigh.formed h k j pos lt ref
    (proj1 (PeakEdit.formed h k (false,([],0))))) as wf.
  assert (dep:depth (hard h k j)<=c).
  { apply (@OutsideHigh.height h k j pos lt). unfold PeakEdit.ref,PeakEdit.wire.
    cbn [depth]. rewrite shallow,gates. cbn [depth]. lia. }
  intro yes. apply (@correct (hard h k j) wf ltac:(lia)) in yes. apply (@FilterHit.classify h k _ wf) in yes.
  exact (@OutsideHigh.negative h k j pos lt (proj1 (proj2 (proj2 yes)))).
Qed.

Lemma force u : vlevel_wf (width h k) u -> depth u<=c ->
  (forall x,val x u<=val x ref) -> hit h k (cover u) c ->
  exists xs,In xs path /\ val xs (cover u)<>val xs (hard h k j).
Proof.
  intros wf dep le high. pose proof (@OutsideHigh.formed h k j pos lt u wf) as formed.
  pose proof (@OutsideHigh.height h k j pos lt u dep) as height.
  assert (yes:run a (cover u)=true).
  { apply (@correct _ formed ltac:(lia)). now apply accepts. }
  apply (@GuardBudget.saving n a (hard h k j) (cover u) (GuardRaise.shift (cover u))).
  - intro xs. specialize (le xs). unfold hard,OutsideHigh.cover. cbn [vlevel_eval].
    unfold vlevel_imax_nat. destruct (val xs (other (h+k) z));lia.
  - intros xs live. symmetry. apply GuardRaise.unchanged.
    unfold hard,OutsideHigh.cover in *. cbn [vlevel_eval] in *.
    unfold vlevel_imax_nat in *. destruct (val xs (other (h+k) z));lia.
  - rewrite yes. intro eq. apply reject. symmetry;assumption.
  - rewrite yes. intro eq. apply (@GuardRaise.fails h k (cover u) (fun E=>collapsed E)
      (or_introl eq_refl) formed).
    apply (@correct _ (GuardRaise.scoped formed)
      (Nat.le_trans _ _ _ (@DepthFloor.shifted h k _ height) deep)). now symmetry.
Qed.

Lemma ticket t : In t (short h k j) ->
  exists xs,In xs path /\ val xs (cover (change t))<>val xs (hard h k j).
Proof.
  intro mem. apply force;[exact (proj2 (PeakEdit.formed h k t))| |apply PeakEdit.below|now apply paid].
  destruct t as [[|] [w i]];unfold PeakEdit.change,PeakEdit.wire;cbn [depth];
    rewrite DepthFloor.edited,outer0,price,gates;cbn [depth];unfold width;lia.
Qed.

Lemma wire : exists xs,In xs path /\ val xs (cover (GuardDrop.drop h k))<>val xs (hard h k j).
Proof.
  apply force;[apply GuardDrop.scoped|rewrite shallow;lia| |exact pulse].
  intro xs. unfold PeakEdit.ref. cbn [vlevel_eval]. lia.
Qed.
End Fixed.

Print Assumptions quiet.
Print Assumptions paid.
Print Assumptions pulse.
Print Assumptions accepts.
Print Assumptions reject.
Print Assumptions force.
Print Assumptions ticket.
Print Assumptions wire.
