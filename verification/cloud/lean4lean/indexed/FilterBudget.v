(** If one outside axis costs more than the high cut, discard every
    high winner using it. Even after paying for the axis query, the
    remaining batch fits in the ordinary low winner budget. *)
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


Definition keep i (t:tag) := negb (fst t && FilterCount.present i (fst (snd t))).
Definition short h k j := filter (keep (h+j)) (PeakCount.tickets h k).
Definition batch h k j := PeakBatch.pulse h k :: map (PeakBatch.ask h k) (short h k j).

Lemma row d xs i : In i (positions (code d xs)) -> 0<nth i xs 0.
Proof.
  induction d as [|d ih];[intros []|]. cbn [code positions].
  destruct (Nat.ltb_spec 0 (nth d xs 0));[intros [<-|m]|intro m];auto. now rewrite code_length.
Qed.

Lemma used h k w i j : length w=width h k -> In (h+j) (positions w) ->
  0<nth (h+j) (PeakBatch.ask h k (true,(w,i))) 0 /\ (j<k -> PeakCount.live h k w).
Proof.
  intros len mem. set (xs:=PeakBatch.ask h k (true,(w,i))).
  assert (mask:code (width h k) xs=w).
  { pose proof (proj1 (SupportWeight.sizes w)).
    pose proof (proj1 (@WinnerFocus.program w i (ccut h k-weight w) ltac:(lia) [])) as eq.
    rewrite len in eq. exact eq. }
  assert (pos:0<nth (h+j) xs 0) by (apply (@row (width h k));now rewrite mask).
  split;[assumption|]. intro lt. pose proof (@outer_lower h k xs j lt).
  unfold PeakCount.live. rewrite <-mask. intro off.
  apply (proj1 (proj2 (WindowGuard.masks h k xs))) in off. lia.
Qed.

Lemma dropped h k j : j<k ->
  length (short h k j)+length (FilterCount.removed (width h k) (h+j))<=PeakCount.price h k.
Proof.
  intro lt.
  set (gone:=map (fun z=>(true,z)) (FilterCount.removed (width h k) (h+j))).
  assert (nd:NoDup gone).
  { unfold gone. pose proof (FilterCount.unique (width h k) (h+j)).
    induction H as [|x l free nd ih];cbn [map];constructor;auto.
    intro bad. apply in_map_iff in bad as [y [eq hit]]. congruence. }
  assert (good:forall t,In t gone -> In t (PeakCount.tickets h k) /\ keep (h+j) t=false).
  { intros t m. apply in_map_iff in m as [[w i] [<- mem]].
    unfold FilterCount.removed in mem. apply WinnerCount.found in mem as [inw win].
    apply FilterCount.masked in inw as [len hit]. split.
    - apply PeakCount.member. split;[assumption|].
      exact (conj (proj2 (@used h k w i j len hit) lt) win).
    - unfold keep. cbn [fst snd andb]. rewrite (proj2 (FilterCount.here _ _) hit). reflexivity. }
  assert (size:length (short h k j++gone)<=length (PeakCount.tickets h k)).
  { apply NoDup_incl_length.
    - apply NoDup_app;[apply NoDup_filter,PeakCount.distinct|assumption|].
      intros t kept del. apply filter_In in kept as [_ yes]. destruct (good t del). congruence.
    - intros t m. rewrite in_app_iff in m. destruct m as [mem|mem].
      + now apply filter_In in mem as [mem _].
      + exact (proj1 (good t mem)). }
  unfold gone in size. now rewrite length_app,length_map,PeakCount.count in size.
Qed.

Lemma savings h k : 0<h -> 0<k ->
  (1+h+h+k)*2^k + 1 <= (h+k)*2^(h+k-1)+2^(h+k)+h.
Proof.
  intros pos out. replace (h+k-1) with (h-1+k) by lia.
  assert (dbl:2^h=2*2^(h-1)) by (rewrite <-Nat.pow_succ_r by lia;f_equal;lia).
  rewrite !Nat.pow_add_r,dbl.
  assert (enough:1+h+h+k <= (h+k)*2^(h-1) + 2*2^(h-1)).
  { destruct (Nat.eq_dec h 1) as [->|ne];[cbn;lia|].
    assert (two:2<=2^(h-1)) by (change (2^1<=2^(h-1));apply Nat.pow_le_mono_r;lia).
    nia. }
  pose proof (Nat.mul_le_mono_r _ _ (2^k) enough). nia.
Qed.

Theorem room h k j : 0<h -> j<k -> S (length (batch h k j))<=amount h k.
Proof.
  intros pos lt. pose proof (@dropped h k j lt) as bound.
  unfold width in bound. rewrite (proj2 (@FilterCount.count (h+k) (h+j) ltac:(lia))) in bound.
  pose proof (@PeakCount.gain h k pos). pose proof (@savings h k pos ltac:(lia)).
  unfold batch. rewrite length_cons,length_map. lia.
Qed.

Print Assumptions used.
Print Assumptions dropped.
Print Assumptions savings.
Print Assumptions room.
