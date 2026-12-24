(** At the higher cut even a full support has room for a unique winner.
    A single independent signal pulse completes the list. *)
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

Definition pulse h k := GuardSignal.ray h k (S (ccut h k)).
Definition ask h k (t:tag) := GuardFocus.probe (ccut h k) (fst (snd t)) (snd (snd t)).
Definition batch h k := pulse h k :: map (ask h k) (PeakCount.tickets h k).

Theorem size h k : length (batch h k)=S (PeakCount.price h k).
Proof. unfold batch. cbn [length]. now rewrite length_map,PeakCount.count. Qed.

Lemma signal h k : ccut h k < val (pulse h k) (out h k).
Proof. exact (proj2 (@GuardRay.escape h k VLZero (S (ccut h k)) (Nat.le_0_l _))). Qed.

Lemma cases h k xs : ccut h k < val xs (out h k) ->
  (code h xs=repeat true h /\ ccut h k<nth (h+k) xs 0) \/
  ccut h k < val xs (if val xs (outside h k)=?0
    then reference h else reference (width h k)).
Proof.
  intro high.
  assert (aux : code h xs=repeat true h /\ ccut h k<nth (h+k) xs 0 \/
    val xs (gate h (VLParam (h+k))) <= Nat.max (ccut h k) (val xs (peak h))).
  { destruct (list_eq_dec Bool.bool_dec (code h xs) (repeat true h)) as [all|ne].
    - destruct (lt_dec (ccut h k) (nth (h+k) xs 0)) as [yes|no];[now left|].
      right. pose proof (WindowGuard.cap h xs (VLParam (h+k))) as cap. cbn [vlevel_eval] in cap. lia.
    - right. pose proof (proj2 (SupportWeight.signal h xs (VLParam (h+k))) ne). lia. }
  destruct aux as [ok|lim];[now left|right].
  pose proof (WindowGuard.cap h xs (strat_numeral (ccut h k))) as bound.
  rewrite strat_numeral_eval in bound.
  unfold out,WindowWorld.out,WindowWorld.base,wrap,floor in high.
  cbn [vlevel_eval] in high. rewrite strat_numeral_eval in high.
  pose proof (GuardDrop.covers h xs).
  destruct (Nat.eqb_spec (val xs (outside h k)) 0) as [zero|live].
  - rewrite zero in high. cbn [vlevel_imax_nat] in high. lia.
  - pose proof (@MarkerRepair.cheaper h k xs live).
    pose proof (@outside_le h k (width h k) xs ltac:(unfold width;lia)).
    pose proof (GuardDrop.covers (width h k) xs).
    unfold vlevel_imax_nat in high. destruct (val xs (outside h k));lia.
Qed.

Theorem reduce d b xs : S d<b ->
  b<val xs (reference d) ->
  exists i, In i (positions (code d xs)) /\
    let ys:=GuardFocus.probe b (code d xs) i in
    code d ys=code d xs /\ val ys (reference d)=S b /\
    forall j, nth j ys 0<=nth j xs 0.
Proof.
  intros small high.
  assert (pos : 0<val xs (peak d)).
  { destruct (Nat.eq_dec (val xs (peak d)) 0) as [zero|];[|lia].
    unfold reference in high. cbn [vlevel_eval] in high. rewrite zero in high. cbn [vlevel_imax_nat] in high. lia. }
  rewrite payment in high by exact pos.
  destruct (SupportWeight.sizes (code d xs)) as [le [_ all]].
  rewrite code_length in le,all.
  assert (big : 1<b-weight (code d xs)) by lia.
  destruct (@GuardFocus.attain d xs (b-weight (code d xs)) ltac:(lia) ltac:(lia)) as [i [hit raised]].
  exists i. split;[exact hit|]. cbv zeta. unfold GuardFocus.probe.
  destruct (WinnerFocus.program (code d xs) i big []) as [mask [_ [_ top]]]. specialize (top hit).
  rewrite code_length in mask,top. split;[exact mask|]. split.
  - rewrite payment by lia. rewrite mask,top. lia.
  - rewrite app_nil_r. apply GuardFocus.trim,raised.
Qed.

Theorem cover h k xs : ccut h k<val xs (out h k) ->
  exists ys, In ys (batch h k) /\ ccut h k<val ys (out h k) /\
    forall i, nth i ys 0<=nth i xs 0.
Proof.
  intro high. destruct (@cases h k xs high) as [[all loud]|big].
  { exists (pulse h k). split;[now left|]. split;[apply signal|].
    intro i. unfold pulse. rewrite GuardSignal.blocks.
    destruct (Nat.ltb_spec i h) as [small|large].
    - now apply (proj1 (GuardLimit.full _ _) all).
    - destruct (Nat.eqb_spec i (h+k));subst;lia. }
  destruct (Nat.eqb_spec (val xs (outside h k)) 0) as [off|live].
  - destruct (@reduce h (ccut h k) xs ltac:(unfold width;lia) big)
      as [i [pos [mask [top le]]]].
    exists (GuardFocus.probe (ccut h k) (code h xs) i).
    split.
    + right. apply in_map_iff. exists (false,(code h xs,i)). split;[reflexivity|].
      apply PeakCount.member. rewrite code_length. auto.
    + split;[unfold out;cbn [vlevel_eval];lia|assumption].
  - destruct (@reduce (width h k) (ccut h k) xs ltac:(lia)
      big) as [i [pos [mask [top le]]]].
    set (ys:=GuardFocus.probe (ccut h k) (code (width h k) xs) i).
    fold ys in mask,top,le. exists ys.
    destruct (masks h k xs) as [cut keep]. fold (width h k) in cut,keep.
    assert (actual : firstn k (List.tl (code (width h k) xs))<>repeat false k) by tauto.
    split.
    + right. apply in_map_iff. exists (true,(code (width h k) xs,i)). split;[reflexivity|].
      apply PeakCount.member. unfold PeakCount.live. rewrite code_length. auto.
    + split;[|exact le]. destruct (masks h k ys) as [_ again].
      fold (width h k) in again. rewrite mask in again.
      assert (on : val ys (outside h k)<>0) by tauto.
      unfold out,WindowWorld.out,WindowWorld.base,wrap. cbn [vlevel_eval].
      unfold vlevel_imax_nat. destruct (val ys (outside h k));lia.
Qed.

Theorem sufficient h k u :
  hit h k u (ccut h k) <->
  exists ys, In ys (batch h k) /\ leap u (out h k) (ccut h k) ys.
Proof.
  split;[|intros (ys & _ & ok);now exists ys].
  intros [xs [lo hi]]. destruct (@cover h k xs hi) as (ys & mem & top & le).
  exists ys. split;[assumption|]. split;[|assumption].
  exact (Nat.le_trans _ _ _ (@GuardLimit.monotone u ys xs le) lo).
Qed.

Print Assumptions size.
Print Assumptions signal.
Print Assumptions cases.
Print Assumptions reduce.
Print Assumptions cover.
Print Assumptions sufficient.
