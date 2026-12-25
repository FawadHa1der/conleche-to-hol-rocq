(** At a single marker the outside cover leaves only two slots
    after the obligatory high probes, wire and the deleted probe.
    This constraint is on one actual adaptive run per outside index. *)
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
From Joint Require PairForce.

Lemma partition h k j : j<k ->
  length (short h k j)+length (FilterCount.removed (width h k) (h+j))=PeakCount.price h k.
Proof.
  intro lt. apply Nat.le_antisymm;[now apply FilterBudget.dropped|].
  set (gone:=map (fun z=>(true,z)) (FilterCount.removed (width h k) (h+j))).
  rewrite <-PeakCount.count.
  replace (length (FilterCount.removed (width h k) (h+j))) with (length gone)
    by (unfold gone;now rewrite length_map).
  rewrite <-length_app. apply NoDup_incl_length;[apply PeakCount.distinct|].
  intros [[|] [w i]] m;apply in_or_app.
  - destruct (FilterCount.present (h+j) w) eqn:on.
    + right. apply PeakCount.member in m as [len [_ win]].
      apply FilterCount.here in on. apply in_map. unfold FilterCount.removed.
      apply WinnerCount.found. split;[now apply FilterCount.masked|assumption].
    + left. apply filter_In. split;[exact m|]. unfold FilterBudget.keep. cbn [fst snd andb]. now rewrite on.
  - left. apply filter_In. split;[exact m|reflexivity].
Qed.

Lemma narrow k j : j<k -> length (short 1 k j)+2=amount 1 k.
Proof.
  intro lt. pose proof (@partition 1 k j lt) as bill. unfold width in bill.
  rewrite (proj2 (@FilterCount.count (1+k) (1+j) ltac:(lia))) in bill.
  replace (1+k-1) with k in bill by lia. rewrite Nat.pow_add_r in bill.
  pose proof (@PeakCount.gain 1 k ltac:(lia)). cbn [Nat.pow] in bill. nia.
Qed.

Section Face.
Variables (h k j:nat).
Hypotheses (pos:0<h) (lt:j<k).
Local Abbreviation d := (width h k).
Local Abbreviation c := (ccut h k).
Local Abbreviation z := (h+j).
Local Abbreviation cover := (OutsideHigh.cover h k j).
Local Abbreviation ref := (PeakEdit.ref h k).
Local Abbreviation hard := (PairForce.hard h k j).

Definition extra xs := (0<?nth z xs 0) ||
  ((0<?val xs (outside h k)) && (val xs (peak d)+weight (code d xs)<?c)).

Lemma hidden xs u : val xs (cover u)<>val xs hard -> val xs u<>val xs ref.
Proof.
  intros diff eq. apply diff. unfold PairForce.hard,OutsideHigh.cover. cbn [vlevel_eval]. now rewrite eq.
Qed.

Lemma dormant xs : val xs (outside h k)=0 -> extra xs=false.
Proof.
  intro off. unfold extra. pose proof (@outer_lower h k xs j lt).
  rewrite off, (proj2 (Nat.ltb_ge 0 (nth z xs 0)) ltac:(lia)). reflexivity.
Qed.

Lemma retained xs t : In t (short h k j) ->
  val xs (cover (PeakEdit.change h k t))<>val xs hard -> extra xs=false.
Proof.
  intros tag diff. apply filter_In in tag as [mem keep].
  destruct t as [[|] [w i]].
  - unfold FilterBudget.keep in keep. cbn [fst snd andb] in keep.
    destruct (@OutsideHigh.changes h k j pos lt w i xs diff) as [mask [_ cost]].
    assert (off:nth z xs 0=0).
    { apply (@OutsideHigh.omitted d xs z ltac:(unfold width;lia)). rewrite mask.
      intro active. apply FilterCount.here in active. now rewrite active in keep. }
    unfold extra. rewrite off,mask,(proj2 (Nat.ltb_ge _ _) cost),andb_false_r. reflexivity.
  - apply dormant. exact (proj1 (@PeakPack.region h k false w i xs (hidden diff))).
Qed.

Lemma reserved xs : val xs (cover (GuardDrop.drop h k))<>val xs hard -> extra xs=false.
Proof.
  intro diff. apply dormant. apply hidden in diff.
  destruct (Nat.eq_dec (val xs (outside h k)) 0) as [off|live];[assumption|].
  pose proof (WindowGuard.cap h xs (VLParam (h+k))) as cap. cbn [vlevel_eval] in cap.
  pose proof (@peak_lower d xs (h+k) ltac:(unfold width;lia)).
  pose proof (@peak_le h d xs ltac:(unfold width;lia)).
  pose proof (GuardDrop.covers d xs).
  unfold PeakEdit.ref,PeakEdit.wire,GuardDrop.drop in diff. cbn [vlevel_eval] in diff.
  unfold vlevel_imax_nat in diff. destruct (val xs (outside h k));lia.
Qed.

Variables (D n:nat) (a:machine n).
Hypotheses (deep:c<=D) (correct:DepthTotal.bounded h k D a).
Local Abbreviation path := (GuardBudget.probes a hard).

Lemma required : S (length (short h k j)) <= length (filter (fun x=>negb (extra x)) path).
Proof.
  destruct (@PairForce.wire h k j pos lt D n a deep correct) as (x & here & diff).
  assert (inside:In x (filter (fun y=>negb (extra y)) path)).
  { apply filter_In. split;[assumption|now rewrite (reserved diff)]. }
  destruct (in_split _ _ inside) as [l [r eq]].
  assert (room:length (short h k j)<=length (l++r)).
  { apply (@WinnerCount.pack _ _ (PeakPack.seen h k) _ (NoDup_filter _ (PeakCount.distinct h k))).
    - intros t t' y _ _ v w. exact (PeakPack.same v w).
    - intros t m. destruct (@PairForce.ticket h k j pos lt D n a deep correct t m)
        as (y & mem & hit).
      assert (seen:PeakPack.seen h k t y) by exact (hidden hit).
      assert (listed:In y (filter (fun p=>negb (extra p)) path)).
      { apply filter_In. split;[assumption|now rewrite (@retained y t m hit)]. }
      rewrite eq,in_app_iff in listed. cbn [In] in listed. exists y. split;[|exact seen].
      rewrite in_app_iff. destruct listed as [yes|[<-|yes]];[auto| |auto].
      exfalso. exact (hidden diff (PeakPack.spare seen)). }
  rewrite eq,length_app. rewrite length_app in room. cbn [length]. lia.
Qed.

Theorem remaining :
  length (filter extra path) + S (length (short h k j)) <= Nat.pred n.
Proof.
  pose proof required. pose proof (filter_length extra path) as parts.
  rewrite GuardBudget.size in parts. lia.
Qed.
End Face.

Theorem tight k j D n (a:machine n) : j<k -> ccut 1 k<=D ->
  DepthTotal.bounded 1 k D a -> n<=amount 1 k+2 ->
  length (filter (extra 1 k j) (GuardBudget.probes a (PairForce.hard 1 k j)))<=2.
Proof.
  intros lt deep correct optimal. pose proof (@narrow k j lt).
  pose proof (@remaining 1 k j ltac:(lia) lt D n a deep correct). lia.
Qed.

Print Assumptions partition.
Print Assumptions narrow.
Print Assumptions hidden.
Print Assumptions dormant.
Print Assumptions retained.
Print Assumptions reserved.
Print Assumptions required.
Print Assumptions remaining.
Print Assumptions tight.
