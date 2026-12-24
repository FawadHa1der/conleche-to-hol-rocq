(** Count all winner probes whose support uses a specified coordinate.
    The word is in reverse coordinate order. *)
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


Definition present j w := if in_dec Nat.eq_dec j (positions w) then true else false.
Definition masks d j := filter (present j) (words d).
Definition removed d j := flat_map pairs (masks d j).

Lemma here j w : present j w=true <-> In j (positions w).
Proof. unfold present. destruct (in_dec _ _ _);intuition discriminate. Qed.

Lemma masked d j w : In w (masks d j) <-> length w=d /\ In j (positions w).
Proof. unfold masks. rewrite filter_In,lengths,here. tauto. Qed.

Lemma front d j b : j<d -> filter (present j) (map (cons b) (words d)) =
  map (cons b) (masks d j).
Proof.
  intro lt. unfold masks.
  assert (all:forall w,In w (words d) -> length w=d) by (intros;now apply lengths).
  revert all. generalize (words d). intros ws. induction ws as [|w ws ih];intro all;[reflexivity|].
  cbn [filter map]. rewrite ih by (intros;apply all;now right).
  assert (eq:present j (b::w)=present j w).
  { apply Bool.eq_true_iff_eq. rewrite !here. cbn [positions].
    rewrite (all w (or_introl eq_refl)). destruct b;cbn;intuition lia. }
  rewrite eq. destruct (present j w);reflexivity.
Qed.

Lemma head d b : filter (present d) (map (cons b) (words d)) =
  if b then map (cons b) (words d) else [].
Proof.
  assert (all:forall w,In w (words d) -> length w=d) by (intros;now apply lengths).
  revert all. generalize (words d). intros ws. induction ws as [|w ws ih];intro all.
  - now destruct b.
  - cbn [filter map]. rewrite ih by (intros;apply all;now right).
    assert (eq:present d (b::w)=b).
    { apply Bool.eq_true_iff_eq. rewrite here. cbn [positions].
      pose proof (all w (or_introl eq_refl)) as width. destruct b;cbn.
      - tauto.
      - split;[intro hit;pose proof (WinnerFocus.size hit);lia|discriminate]. }
    rewrite eq. now destruct b.
Qed.

Lemma show_words d : words (S d)=map (cons false) (words d) ++ map (cons true) (words d).
Proof. reflexivity. Qed.

Lemma count d j : j<S d ->
  length (masks (S d) j)=2^d /\ length (removed (S d) j)=d*2^(d-1)+2^d.
Proof.
  revert j. induction d as [|d ih];intros j lt.
  - assert (j=0) by lia. subst. split;reflexivity.
  - unfold removed,masks. rewrite (show_words (S d)),filter_app.
    destruct (Nat.eq_dec j (S d)) as [->|ne].
    + rewrite !head. cbn [app]. rewrite length_map,WinnerCount.extend,SparseQueries.count.
      now rewrite <-(@WinnerCount.count (S d)).
    + rewrite !front by lia. destruct (ih j ltac:(lia)) as [tally pool_size].
      unfold removed in pool_size. rewrite length_app,!length_map,flat_map_app,length_app,
        !WinnerCount.extend.
      unfold word in tally. rewrite tally,pool_size.
      destruct d;[cbn [Nat.sub Nat.pow] in *;lia|]. cbn [Nat.sub Nat.pow] in *.
      rewrite !Nat.sub_0_r in *. split;nia.
Qed.

Lemma unique d j : NoDup (removed d j).
Proof.
  unfold removed,masks. pose proof (NoDup_filter (present j) (SparseQueries.distinct d)).
  revert H. generalize (filter (present j) (words d)). intros ws nd.
  induction nd as [|w ws free nd ih];[constructor|]. cbn [flat_map].
  apply NoDup_app;[apply WinnerCount.unique|exact ih|].
  intros [r i] a b. apply WinnerCount.member in a as [-> _]. apply WinnerCount.found in b. tauto.
Qed.

Print Assumptions masked.
Print Assumptions count.
Print Assumptions unique.
