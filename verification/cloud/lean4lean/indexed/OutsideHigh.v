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

(** Hide the unbounded signal only on the singleton face of a
    spare outside coordinate. Reserve the high cut as a common
    floor on all active outside faces. *)
Lemma omitted d xs i : i<d -> ~In i (positions (code d xs)) -> nth i xs 0=0.
Proof.
  induction d as [|d ih];intro lt;[lia|]. cbn [code positions].
  destruct (Nat.ltb_spec 0 (nth d xs 0));cbn [In];rewrite ?code_length;
    intro absent;destruct (Nat.eq_dec i d) as [->|ne];try lia;try tauto;apply ih;auto;lia.
Qed.
Lemma vanish d xs i : (forall j,j<d -> j<>i -> nth j xs 0=0) ->
  val xs (other d i)=0.
Proof.
  induction d as [|d ih];[reflexivity|]. intro off.
  specialize (ih ltac:(intros;apply off;lia)). cbn [other].
  destruct (Nat.eqb_spec d i);[exact ih|]. cbn [vlevel_eval]. now rewrite ih,off by lia.
Qed.

Section Spare.
Variables (h k j:nat).
Local Abbreviation d := (width h k).
Local Abbreviation b := (bcut h k).
Local Abbreviation c := (ccut h k).
Local Abbreviation z := (h+j).
Local Abbreviation guard := (other (h+k) z).
Local Abbreviation ref := (PeakEdit.ref h k).
Local Abbreviation out := (MarkerWorld.out h k).
Hypothesis pos:0<h.
Hypothesis spare:j<k.

Definition cover u :=
  VLMax (VLIMax u guard)
    (VLMax (VLIMax (strat_numeral c) (outside h k))
           (VLIMax (DeepPoint.add c (VLParam z)) (VLParam z))).

Lemma formed u : vlevel_wf d u -> vlevel_wf d (cover u).
Proof.
  intro wf. assert (at_z:vlevel_wf d (VLParam z)) by (cbn;unfold width;lia).
  split;[split;[assumption|apply WinnerPeak.scoped;unfold width;lia]|]. split.
  - split;[exact (vlevel_wf_mono _ (Nat.le_0_l _) (strat_numeral_wf _))|].
    apply outside_wf;unfold width;lia.
  - split;[apply DeepPoint.valid|];exact at_z.
Qed.
Lemma height u : depth u<=c -> depth (cover u)<=c.
Proof.
  intro lim. unfold cover. cbn [depth].
  rewrite DeepPoint.height,DepthFloor.other_zero,numeral,outer0. cbn [depth]. lia.
Qed.

Lemma free u : route h k j (cover u).
Proof.
  assert (price:forall s,val (line h k j s) (cover u)=S c).
  { intro s. set (x:=line h k j s).
    assert (off:val x guard=0).
    { apply vanish. intros n lt ne. unfold x. rewrite side by assumption.
      destruct (Nat.eqb_spec n z),(Nat.eqb_spec n (h+k));lia. }
    assert (unit:nth z x 0=1) by (unfold x;rewrite side,Nat.eqb_refl by assumption;reflexivity).
    pose proof (@outer_lower h k x j spare).
    pose proof (@outside_le h k (h+k) x ltac:(lia)).
    pose proof (SignalRouteGame.tiny h k j s) as bound. fold x in bound.
    unfold cover. cbn [vlevel_eval]. rewrite off,DeepPoint.raised,strat_numeral_eval.
    cbn [vlevel_eval]. rewrite unit. unfold vlevel_imax_nat. destruct (val x (outside h k));lia. }
  apply constant. intro s. now rewrite !price.
Qed.

Lemma ceiling u xs : nth z xs 0=0 -> val xs (peak d)<=c -> val xs u<=c ->
  val xs (cover u)<=c.
Proof.
  intros off top ok.
  pose proof (@peak_le (h+k) d xs ltac:(unfold width;lia)).
  pose proof (proj1 (bounds (h+k) z xs)).
  pose proof (@outside_le h k d xs ltac:(unfold width;lia)).
  unfold cover. cbn [vlevel_eval]. rewrite off,strat_numeral_eval.
  unfold vlevel_imax_nat. destruct (val xs guard),(val xs (outside h k));lia.
Qed.

Lemma no_outside u xs : val xs (outside h k)=0 -> val xs u<=val xs ref ->
  val xs (cover u)<=val xs ref.
Proof.
  intros off le. pose proof (@outer_lower h k xs j spare).
  assert (zero:nth z xs 0=0) by lia.
  assert (sm:val xs guard<=val xs (peak h)).
  { rewrite GuardSignal.outside_zero in off.
    pose proof (proj1 (bounds (h+k) z xs)).
    assert (cap:val xs (peak (h+k))<=val xs (peak h)).
    { apply peak_cap. intros n lt. destruct (lt_dec n h).
      - now apply peak_lower.
      - rewrite off by lia. lia. }
    lia. }
  unfold cover. cbn [vlevel_eval]. rewrite off,zero.
  pose proof (GuardDrop.covers h xs).
  unfold PeakEdit.ref,GuardDrop.drop in *. cbn [vlevel_eval] in *.
  destruct (val xs guard);cbn [vlevel_imax_nat];lia.
Qed.

Lemma negative : ~PeakCuts.hit h k (cover ref) c.
Proof.
  intros (xs & lo & hi).
  assert (zero:nth z xs 0=0).
  { unfold cover in lo. cbn [vlevel_eval] in lo. rewrite DeepPoint.raised in lo.
    cbn [vlevel_eval] in lo. unfold vlevel_imax_nat in lo. destruct (nth z xs 0);lia. }
  destruct (Nat.eq_dec (val xs guard) 0) as [off|on].
  - assert (empty:val xs (peak (h+k))=0).
    { pose proof (proj2 (proj2 (bounds (h+k) z xs))).
      destruct (Nat.eq_dec (val xs (peak (h+k))) 0);[assumption|].
      specialize (H ltac:(lia)). lia. }
    pose proof (@peak_le h (h+k) xs ltac:(lia)).
    pose proof (@outside_le h k (h+k) xs ltac:(lia)).
    assert (absent:code h xs<>repeat true h).
    { intro full. pose proof (proj2 (proj1 (SupportWeight.signal h xs VLZero) full) pos). lia. }
    pose proof (@partial_price h k xs absent ltac:(lia)) as small.
    assert (zero_m:val xs (peak h)=0) by lia.
    unfold reference in small. cbn [vlevel_eval] in small. rewrite zero_m in small. cbn [vlevel_imax_nat] in small. lia.
  - apply (@PeakEdit.misses h k). exists xs. split;[|assumption].
    unfold cover in lo. cbn [vlevel_eval] in lo. unfold vlevel_imax_nat in lo.
    destruct (val xs guard);lia.
Qed.

Variables (w:word) (i:nat).
Local Abbreviation t := (true,(w,i)).
Local Abbreviation cut := (PeakEdit.change h k t).
Hypothesis label : In t (PeakCount.tickets h k).
Hypothesis missing : ~In z (positions w).

Lemma low : val [] (cover cut)=0 /\ hit h k (cover cut) b.
Proof.
  assert (pay:forall xs,val xs (outside h k)=0 ->
    val xs (cover cut)<=val xs (GuardBlock.block h k)).
  { intros xs off. eapply Nat.le_trans;[apply no_outside;[assumption|apply PeakEdit.below]|apply PeakEdit.bound]. }
  split.
  - pose proof (pay [] (@MarkerRepair.short h k [] ltac:(cbn;lia))).
    pose proof (@GuardBlock.floor h k pos). lia.
  - exists (GuardLimit.point h).
    destruct (GuardDrop.repair h k) as [lo hi]. split;[|assumption].
    assert (len:length (GuardLimit.point h)=h) by (rewrite GuardLimit.point_eq,repeat_length;reflexivity).
    eapply Nat.le_trans;[apply pay,MarkerRepair.short;lia|].
    unfold GuardBlock.block. cbn [vlevel_eval]. rewrite nth_overflow by lia. lia.
Qed.

Lemma high : hit h k (cover cut) c.
Proof.
  set (xs:=PeakBatch.ask h k t).
  destruct (@PeakRepair.repair h k t label) as [cost loud]. fold xs in cost,loud.
  exists xs. split;[|assumption]. apply ceiling;[| |assumption].
  all:destruct (proj1 (PeakCount.member h k true w i) label) as (len & live & winner);
    destruct (@PeakRepair.paid d c w i ltac:(lia) len winner)
      as (_ & mask & _ & _ & top);change (code d xs=w) in mask.
  - apply (@omitted d xs z ltac:(unfold width;lia)). now rewrite mask.
  - exact top.
Qed.

Lemma changes xs : val xs (cover cut)<>val xs (cover ref) ->
  code d xs=w /\ val xs (other d i)<val xs (peak d) /\ c<=val xs (peak d)+weight w.
Proof.
  intro diff.
  assert (seen:PeakPack.seen h k t xs).
  { intro eq. unfold cover in diff. cbn [vlevel_eval] in diff. now rewrite eq in diff. }
  destruct (PeakPack.region seen) as (on & mask & unique).
  split;[exact mask|]. split;[assumption|].
  assert (charge:c<val xs ref).
  { pose proof (@PeakEdit.below h k t xs). unfold cover in diff.
    cbn [vlevel_eval] in diff. rewrite strat_numeral_eval in diff.
    unfold vlevel_imax_nat in diff.
    destruct (val xs (outside h k)),(val xs guard);lia. }
  pose proof (@outside_le h k d xs ltac:(unfold width;lia)).
  pose proof (@peak_le h d xs ltac:(unfold width;lia)).
  pose proof (@MarkerRepair.cheaper h k xs on).
  pose proof (@WindowGuard.cap h xs (VLParam (h+k))) as wire_cap.
  pose proof (@peak_lower d xs (h+k) ltac:(unfold width;lia)).
  pose proof (@payment d xs ltac:(lia)) as bill. rewrite mask in bill.
  unfold PeakEdit.ref,GuardDrop.drop,PeakEdit.wire in charge. cbn [vlevel_eval] in charge,wire_cap.
  unfold vlevel_imax_nat in charge. destruct (val xs (outside h k));lia.
Qed.

Theorem required D qs read : c<=D -> works h k D qs read ->
  exists xs,In xs qs /\ code d xs=w /\ val xs (other d i)<val xs (peak d) /\
    c<=val xs (peak d)+weight w.
Proof.
  intros deep ok. destruct (PeakEdit.formed h k t) as [fr fc].
  assert (yes:PeakMachine.total h k (cover cut)).
  { apply (@FilterHit.classify h k _ (formed fc)). destruct low as [zero cheap].
    split;[assumption|]. split;[assumption|]. split;[apply high|].
    right. exists j. split;[lia|apply free]. }
  assert (no:~PeakMachine.total h k (cover ref)).
  { intro all. apply (@FilterHit.classify h k _ (formed fr)) in all. exact (negative (proj1 (proj2 (proj2 all)))). }
  assert (dr:depth ref<=c).
  { unfold PeakEdit.ref,PeakEdit.wire. cbn [depth]. rewrite shallow,gates. cbn [depth]. lia. }
  assert (dc:depth cut<=c).
  { unfold PeakEdit.change,PeakEdit.wire. cbn [depth].
    rewrite DepthFloor.edited,outer0,price,gates. cbn [depth]. unfold width. lia. }
  destruct (@DeepLower.distinguish h k D qs read _ _ ok (formed fc) (formed fr)
    (Nat.le_trans _ _ _ (height dc) deep) (Nat.le_trans _ _ _ (height dr) deep)
    yes no) as (xs & mem & diff).
  exists xs. split;[assumption|exact (@changes xs diff)].
Qed.
End Spare.

Print Assumptions omitted.
Print Assumptions vanish.
Print Assumptions formed.
Print Assumptions height.
Print Assumptions free.
Print Assumptions ceiling.
Print Assumptions no_outside.
Print Assumptions negative.
Print Assumptions low.
Print Assumptions high.
Print Assumptions changes.
Print Assumptions required.
