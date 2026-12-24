(** Values on the three rows and separation of their masks. *)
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

From Joint Require FilterLight FilterHeavy FilterTotal LastTotal.
From Joint Require SideGame.

From Joint Require Import TripleRow.


Definition block h k j := [solo h k j;sidewin h k j;pulsewin h k j].
Definition blocks h k js := flat_map (block h k) js.

Lemma plain h k j d u : j<k ->
  val (row d (solo h k j)) u=val (spike (h+j) (S d)) u.
Proof.
  intro lt. apply SignalRoute.ext. intro r. unfold solo. rewrite at_slot,slot by assumption.
  destruct (in_dec _ _ _),(Nat.eqb_spec r (h+j));cbn in *;intuition congruence.
Qed.

Lemma lit h k j d u : j<k ->
  val (row d (pulsewin h k j)) u=val (line h k j d) u.
Proof.
  intro lt. apply SignalRoute.ext. intro r. unfold pulsewin. rewrite at_slot,side by assumption.
  destruct (in_dec _ _ _),(Nat.eqb_spec r (h+j)),(Nat.eqb_spec r (h+k));cbn in *;intuition lia.
Qed.

Lemma rises h k j d : j<k -> 0<d ->
  forall r,nth r (line h k j 1) 0<=nth r (row d (sidewin h k j)) 0.
Proof.
  intros lt pos r. unfold sidewin. rewrite at_slot,side by assumption.
  destruct (in_dec _ _ _),(Nat.eqb_spec r (h+j)),(Nat.eqb_spec r (h+k));cbn in *;intuition lia.
Qed.

Lemma enabled h k j d : j<k -> forall t, In t (block h k j) -> 0<d ->
  0<nth (h+j) (row d t) 0.
Proof.
  intros lt t [<-|[<-|[<-|[]]]] pos;unfold solo,sidewin,pulsewin;rewrite at_slot by assumption;
  destruct (in_dec _ _ _),(Nat.eqb_spec (h+j) (h+j)),(Nat.eqb_spec (h+j) (h+k));cbn in *;intuition lia.
Qed.

Lemma mask_eq h k i j a b : i<k -> j<k -> mask h k i a=mask h k j b -> a=b /\ i=j.
Proof.
  intros il jl e. apply (f_equal positions) in e. rewrite !members in e by assumption.
  destruct a,b;cbn in e;try discriminate;injection e;intuition lia.
Qed.

Lemma different h k i j t : i<k -> j<k -> In t (block h k i) -> In t (block h k j) -> i=j.
Proof.
  intros il jl. unfold block,solo,sidewin,pulsewin,token.
  intros [<-|[<-|[<-|[]]]] [e|[e|[e|[]]]];apply (f_equal (fun x:tag=>fst (snd x))) in e;
    cbn [fst snd] in e;symmetry;exact (proj2 (@mask_eq h k j i _ _ jl il e)).
Qed.

Lemma nodup h k j : j<k -> NoDup (block h k j).
Proof.
  intro lt. assert (ne:mask h k j true <> mask h k j false).
  { intro e. destruct (@mask_eq h k j j _ _ lt lt e). discriminate. }
  assert (out:h+j<>h+k) by lia. unfold block,solo,sidewin,pulsewin,token.
  constructor;[cbn [In];intuition congruence|]. constructor;[cbn [In];intuition congruence|].
  constructor;[cbn;tauto|constructor].
Qed.

Lemma low_member h k j : 0<h -> j<k -> incl (block h k j) (MarkerCount.tickets h k).
Proof.
  intros pos lt t [<-|[<-|[<-|[]]]];apply TripleRow.listed;try assumption;rewrite members by assumption;cbn;auto.
Qed.

Lemma kept h k j i : j<k -> i<k -> i<>j ->
  forall t, In t (block h k j) -> FilterBudget.keep (h+i) t=true.
Proof.
  intros jl il ne t [<-|[<-|[<-|[]]]];unfold FilterBudget.keep,solo,sidewin,pulsewin,token;
  cbn [fst snd andb];rewrite negb_true_iff;apply Bool.not_true_is_false;rewrite FilterCount.here,
    members by assumption;cbn;intuition lia.
Qed.

Print Assumptions plain.
Print Assumptions lit.
Print Assumptions rises.
Print Assumptions enabled.
Print Assumptions different.
Print Assumptions nodup.
Print Assumptions low_member.
Print Assumptions kept.
