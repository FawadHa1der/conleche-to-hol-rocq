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
From Joint Require Import FlatList.
From Joint Require PeakCount OutsideHigh OutsideLow.

(** Count actual rows on one fixed mask. Additional hypotheses about
    query heights, representation or decoding are unnecessary. *)
Section Face.
Variables (h k D:nat) (qs:list (list nat)) (read:list nat->bool).
Variables (w:word) (j:nat).
Local Abbreviation d := (width h k).
Local Abbreviation c := (ccut h k).
Definition on_mask xs :=
  if list_eq_dec Bool.bool_dec (code d xs) w then true else false.
Definition high xs := c<=?val xs (peak d)+weight w.
Definition rows := filter on_mask qs.

Hypotheses (pos:0<h) (deep:c<=D) (ok:works h k D qs read).
Hypotheses (spare:j<k) (missing:~In (h+j) (positions w)).

Lemma winners : length w=d -> PeakCount.live h k w ->
  weight w<=length (filter high rows).
Proof.
  intros len live. rewrite <-WinnerFocus.number.
  apply (@WinnerCount.pack nat (list nat)
    (fun i xs=>val xs (other d i)<val xs (peak d)) (positions w)).
  - apply WinnerFocus.fresh.
  - intros i r xs _ _ a b. exact (@WinnerLower.unique d i r xs a b).
  - intros i mem.
    assert (tag:In (true,(w,i)) (PeakCount.tickets h k)).
    { apply PeakCount.member. auto. }
    destruct (@OutsideHigh.required h k j pos spare w i tag missing D qs read deep ok)
      as (xs & inq & shape & won & price).
    exists xs. split;[|assumption]. unfold rows. rewrite !filter_In.
    split;[split;[assumption|]|apply Nat.leb_le;assumption].
    unfold on_mask. destruct (list_eq_dec _ _ _);congruence.
Qed.

Theorem surcharge i : In (w,i) (WindowExactCount.labels h k) ->
  S (weight w)<=length rows.
Proof.
  intro tag. destruct (proj1 (WindowExactCount.listed _ _ _ _) tag)
    as (len & [_ live] & win).
  pose proof (winners len live).
  destruct (@OutsideLow.required h k D qs read w i pos deep ok tag)
    as (x & mem & shape & low).
  assert (here:In x rows).
  { unfold rows. rewrite filter_In. split;[assumption|].
    unfold on_mask. destruct (list_eq_dec _ _ _);congruence. }
  assert (small:high x=false) by (unfold high;apply Nat.leb_gt;lia).
  destruct (in_split _ _ here) as (l & r & cut).
  rewrite cut,filter_app,length_app in H. cbn [filter] in H. rewrite small in H.
  rewrite cut,length_app. cbn [length]. pose proof (filter_length high l).
  pose proof (filter_length high r). lia.
Qed.
End Face.

Print Assumptions winners.
Print Assumptions surcharge.
