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

From Joint Require PairForce PairForceCount TripleRow TripleShape SidePack SideWeight.
From Joint Require ManyWorld.
Import ManyWorld.
(** The old cover charges c on every nonempty exterior. Removing this
    charge leaves its test at c unchanged. The three new floors can
    be varied independently below c, since a live Z already pays
    for the signal in the underlying winner edit or drop. *)
Section Fixed.
Variables (k j l:nat).
Hypotheses (jl:j<k) (ll:l<k) (ne:j<>l).
Local Abbreviation d := (width 1 k).
Local Abbreviation b := (bcut 1 k).
Local Abbreviation c := (ccut 1 k).
Local Abbreviation Y := (1+j).
Local Abbreviation Z := (1+l).
Local Abbreviation T := (1+k).
Local Abbreviation guard := (other T Y).
Local Abbreviation paint := (coat k j l).
Local Abbreviation cover := (OutsideHigh.cover 1 k j).
Local Abbreviation ref := (PeakEdit.ref 1 k).
Local Abbreviation cut := (PeakEdit.change 1 k).

Lemma formed m z p u : vlevel_wf d u -> vlevel_wf d (paint m z p u).
Proof.
  intro wf.
  assert (n:forall a,vlevel_wf d (strat_numeral a)).
  { intro a. exact (vlevel_wf_mono _ (Nat.le_0_l _) (strat_numeral_wf _)). }
  destruct (@OutsideHigh.formed 1 k j ltac:(lia) jl u wf) as [left [_ right]].
  split;[exact (conj left right)|].
  split;[split;[apply n|unfold width;cbn [vlevel_wf];lia]|].
  split;[split;[apply n|unfold width;cbn [vlevel_wf];lia]|].
  split;[split;[apply n|unfold width;cbn [vlevel_wf];lia]|unfold width;cbn [vlevel_wf];lia].
Qed.

Lemma height m z p u : m<=c -> z<=c -> p<=c -> depth u<=c ->
  depth (paint m z p u)<=c.
Proof.
  intros. unfold coat,core. cbn [depth].
  rewrite DeepPoint.height,DepthFloor.other_zero,!numeral. cbn [depth]. lia.
Qed.

Lemma covered u x : val x (core k j u)<=val x (cover u).
Proof. unfold core,OutsideHigh.cover. cbn [vlevel_eval]. lia. Qed.

Lemma includes u x : val x (peak T)<=val x (core k j u).
Proof.
  pose proof (proj2 (proj2 (bounds T Y x))) as max.
  unfold core. cbn [vlevel_eval].
  destruct (lt_dec (val x guard) (val x (peak T))) as [lt|le].
  - specialize (max lt). unfold vlevel_imax_nat. destruct (nth Y x 0);lia.
  - unfold vlevel_imax_nat. destruct (val x guard);lia.
Qed.

Lemma recover u x : val x (core k j u)<=c -> val x (cover u)<=c.
Proof.
  intro ok. pose proof (includes u x). pose proof (@outside_le 1 k T x ltac:(lia)).
  assert (low:val x (VLIMax (strat_numeral c) (outside 1 k))<=c).
  { cbn [vlevel_eval]. rewrite strat_numeral_eval. unfold vlevel_imax_nat.
    destruct (val x (outside 1 k));lia. }
  unfold core in ok. unfold OutsideHigh.cover. cbn [vlevel_eval] in ok,low |- *. lia.
Qed.

Definition carries u :=
  forall x,val x (outside 1 k)<>0 -> nth T x 0<=val x u.

Lemma drop_carries : carries (GuardDrop.drop 1 k).
Proof.
  intros x on. pose proof (@peak_lower d x T ltac:(unfold width;lia)).
  pose proof (GuardDrop.covers d x).
  unfold GuardDrop.drop. cbn [vlevel_eval]. unfold vlevel_imax_nat.
  destruct (val x (outside 1 k));lia.
Qed.

Lemma cut_carries t : carries (cut t).
Proof.
  intros x on. pose proof (@peak_lower d x T ltac:(unfold width;lia)).
  pose proof (GuardDrop.covers d x).
  destruct t as [[] [w i]];unfold PeakEdit.change;cbn [vlevel_eval].
  - unfold edit. cbn [vlevel_eval]. unfold vlevel_imax_nat.
    destruct (val x (outside 1 k)),(val x (peak d));lia.
  - unfold vlevel_imax_nat. destruct (val x (outside 1 k));lia.
Qed.

Lemma retain m z p u x : m<=c -> z<=c -> p<=c -> carries u ->
  val x (cover u)<=c -> val x (paint m z p u)<=c.
Proof.
  intros mc zc pc paid low.
  assert (cheap:val x (core k j u)<=c) by exact (Nat.le_trans _ _ _ (covered u x) low).
  pose proof (includes u x).
  pose proof (@peak_lower T x 0 ltac:(lia)).
  pose proof (@included T Y Z x ltac:(lia) ltac:(lia)) as via.
  pose proof (@peak_lower T x Z ltac:(lia)).
  assert (bill:0<nth Z x 0 -> nth T x 0<=c).
  { intro zlive. pose proof (@outer_lower 1 k x l ll).
    specialize (paid x ltac:(lia)). unfold core in cheap. cbn [vlevel_eval] in cheap.
    unfold vlevel_imax_nat in cheap. destruct (val x guard);lia. }
  unfold coat. cbn [vlevel_eval]. rewrite !strat_numeral_eval.
  unfold vlevel_imax_nat. destruct (nth 0 x 0),(nth Z x 0),(nth T x 0);lia.
Qed.

Lemma high m z p t : m<=c -> z<=c -> p<=c -> In t (short 1 k j) ->
  hit 1 k (paint m z p (cut t)) c.
Proof.
  intros mc zc pc mem.
  destruct (@PairForce.paid 1 k j ltac:(lia) jl t mem) as [x [cheap loud]].
  exists x. split;[apply retain;try assumption;apply cut_carries|assumption].
Qed.

Lemma free m z p u : route 1 k j (paint m z p u).
Proof.
  assert (price:forall s,val (line 1 k j s) (paint m z p u)=S c).
  { intro s. set (x:=line 1 k j s).
    assert (off:val x guard=0).
    { apply OutsideHigh.vanish. intros i lt diff. unfold x. rewrite side by assumption.
      destruct (Nat.eqb_spec i Y),(Nat.eqb_spec i T);lia. }
    assert (unit:nth Y x 0=1) by (unfold x;rewrite side,Nat.eqb_refl by assumption;reflexivity).
    assert (mz:nth 0 x 0=0) by (unfold x;rewrite side by assumption;reflexivity).
    assert (zz:nth Z x 0=0).
    { unfold x. rewrite side by assumption.
      destruct (Nat.eqb_spec Z Y),(Nat.eqb_spec Z T);lia. }
    unfold coat,core. cbn [vlevel_eval]. rewrite off,DeepPoint.raised. cbn [vlevel_eval].
    rewrite unit,mz,zz. cbn [vlevel_imax_nat]. lia. }
  apply constant. intro s. now rewrite !price.
Qed.

Lemma no_outside u x : val x (outside 1 k)=0 -> val x u<=val x ref ->
  val x (core k j u)<=val x (GuardBlock.block 1 k).
Proof.
  intros off lo. eapply Nat.le_trans;[exact (covered u x)|].
  eapply Nat.le_trans;[exact (@OutsideHigh.no_outside 1 k j ltac:(lia) jl u x off lo)|].
  apply PeakEdit.bound.
Qed.

Lemma accepts m z p u : vlevel_wf d u -> (forall x,val x u<=val x ref) ->
  hit 1 k (paint m z p u) c -> (m<=b \/ hit 1 k (paint m z p u) b) ->
  total 1 k (paint m z p u).
Proof.
  intros wf under last low.
  apply (@FilterHit.classify 1 k _ (@formed m z p u wf)).
  split.
  - pose proof (@no_outside u [] (@MarkerRepair.short 1 k [] ltac:(cbn;lia)) (under [])).
    pose proof (@GuardBlock.floor 1 k ltac:(lia)).
    unfold coat. cbn [vlevel_eval]. rewrite !nth_overflow by (cbn;lia).
    cbn [vlevel_imax_nat]. lia.
  - split.
    + destruct low as [mc|yes];[|assumption].
      exists (GuardLimit.point 1). destruct (GuardDrop.repair 1 k) as [lo hi].
      split;[|assumption].
      assert (len:length (GuardLimit.point 1)=1) by
        (rewrite GuardLimit.point_eq,repeat_length;reflexivity).
      pose proof (@no_outside u _ (@MarkerRepair.short 1 k (GuardLimit.point 1) ltac:(lia))
        (under (GuardLimit.point 1))) as cap.
      unfold GuardBlock.block in cap. cbn [vlevel_eval] in cap. rewrite nth_overflow in cap by lia.
      unfold coat. cbn [vlevel_eval]. rewrite GuardLimit.unit by lia.
      rewrite nth_overflow by lia. cbn [vlevel_imax_nat]. rewrite strat_numeral_eval. lia.
    + split;[assumption|]. right. exists j. split;[lia|apply free].
Qed.

Theorem positive m z p t : m<=c -> z<=c -> p<=c -> In t (short 1 k j) ->
  (m<=b \/ hit 1 k (paint m z p (cut t)) b) ->
  total 1 k (paint m z p (cut t)).
Proof.
  intros mc zc pc mem low. apply accepts.
  - exact (proj2 (PeakEdit.formed 1 k t)).
  - apply PeakEdit.below.
  - now apply high.
  - assumption.
Qed.

Lemma edit_depth t : depth (cut t)<=c.
Proof.
  destruct t as [[|] [w i]];unfold PeakEdit.change,PeakEdit.wire;cbn [depth];
    rewrite DepthFloor.edited,outer0,PeakCuts.price,gates;cbn [depth];unfold width;lia.
Qed.

Lemma winner t : In t (short 1 k j) ->
  vlevel_wf d (paint b c c (cut t)) /\ depth (paint b c c (cut t))<=c /\
  total 1 k (paint b c c (cut t)).
Proof.
  intro mem. split;[apply formed;exact (proj2 (PeakEdit.formed 1 k t))|].
  split;[apply height;try lia;apply edit_depth|].
  apply positive;[lia|lia|lia|assumption|left;lia].
Qed.

Lemma release :
  vlevel_wf d (paint b c c (GuardDrop.drop 1 k)) /\
  depth (paint b c c (GuardDrop.drop 1 k))<=c /\
  total 1 k (paint b c c (GuardDrop.drop 1 k)).
Proof.
  split;[apply formed,GuardDrop.scoped|].
  split;[apply height;try lia;rewrite shallow;lia|].
  apply accepts.
  - apply GuardDrop.scoped.
  - intro x. unfold PeakEdit.ref. cbn [vlevel_eval]. lia.
  - destruct (@PairForce.pulse 1 k j ltac:(lia) jl) as [x [cheap loud]].
    exists x. split;[apply retain;[lia|lia|lia|apply drop_carries|assumption]|assumption].
  - left;lia.
Qed.

Lemma negative : vlevel_wf d (base k j l) /\ depth (base k j l)<=c /\
  ~total 1 k (base k j l).
Proof.
  assert (wf:vlevel_wf d (base k j l)).
  { apply formed. exact (proj1 (PeakEdit.formed 1 k (false,([],0)))). }
  split;[assumption|]. split.
  - apply height;try lia. unfold PeakEdit.ref,PeakEdit.wire.
    cbn [depth]. rewrite shallow,gates. cbn [depth]. lia.
  - intro yes. apply (@FilterHit.classify 1 k _ wf) in yes.
    destruct yes as (_ & _ & [x [lo hi]] & _).
    apply (@OutsideHigh.negative 1 k j ltac:(lia) jl).
    exists x. split;[|exact hi]. apply recover.
    unfold base,coat in lo. cbn [vlevel_eval] in lo. lia.
Qed.

Theorem win t : In t (short 1 k j) -> ManyWorld.valid k (ManyWorld.high k j l t).
Proof.
  intro mem. destruct (@winner t mem) as [wf [dep yes]].
  exact (conj wf (conj dep (conj yes negative))).
Qed.

Theorem drop : ManyWorld.valid k (ManyWorld.wire k j l).
Proof.
  destruct release as [wf [dep yes]].
  exact (conj wf (conj dep (conj yes negative))).
Qed.
End Fixed.
Print Assumptions formed.
Print Assumptions height.
Print Assumptions covered.
Print Assumptions includes.
Print Assumptions recover.
Print Assumptions drop_carries.
Print Assumptions cut_carries.
Print Assumptions retain.
Print Assumptions high.
Print Assumptions free.
Print Assumptions no_outside.
Print Assumptions accepts.
Print Assumptions positive.
Print Assumptions edit_depth.
Print Assumptions winner.
Print Assumptions release.
Print Assumptions negative.
Print Assumptions win.
Print Assumptions drop.
