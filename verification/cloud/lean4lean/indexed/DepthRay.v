(** A known successor-depth ceiling buys a common signal height.
    Each observed line below that height also gives its base price. *)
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

From Joint Require Import TripleShape.

From Joint Require Import TriplePack.
From Joint Require FilterReuse.

From Joint Require Import TripleRead.

From Joint Require Import TripleAsk.
Local Abbreviation oracle := FilterReuse.oracle.

From Joint Require Import TripleFill.

From Joint Require Import TripleAxis.

From Joint Require TripleHeavy TripleShort.
From Joint Require Import FilterLight.
Local Abbreviation spare := TripleShort.spare.

From Joint Require TripleLight PeakStatic PeakStaticTwo PeakStaticCost.
Local Abbreviation solves := PeakLower.solves.

From Joint Require TripleTotal.

Definition safe h k q u :=
  width h k<q /\ forall j,j<=k -> val (line h k j 0) u<q.

Definition height h k D := S (Nat.max (width h k) (S D)).
Lemma ceiling h k D u : vlevel_wf (width h k) u -> depth u<=D ->
  safe h k (height h k D) u.
Proof.
  intros wf le. unfold height. split;[lia|]. intros j lt.
  assert (cap:forall i,i<width h k -> nth i (line h k j 0) 0<=1).
  { intros i small. destruct (Nat.eq_dec j k) as [->|ne].
    - rewrite SignalRoute.last,GuardSignal.blocks.
      destruct (Nat.ltb_spec i h),(Nat.eqb_spec i (h+k));lia.
    - rewrite side by lia. destruct (Nat.eqb_spec i (h+j)),(Nat.eqb_spec i (h+k));lia. }
  pose proof (@SignalRoute.upper _ _ _ _ wf cap). lia.
Qed.

Lemma price h k j q u : j<=k -> safe h k q u ->
  (val (line h k j q) u<q <-> route h k j u).
Proof. intros le [_ big]. symmetry. apply ray_test;auto. Qed.

Lemma free h k j q u : val (line h k j q) u<q ->
  route h k j u /\ val (line h k j q) u=val (line h k j 0) u.
Proof.
  intro cheap. pose proof (@SignalRoute.local h k j u q cheap) as e.
  split;[apply constant|apply e]. exact e.
Qed.

(** Once there is a free line we only need one cut, selected by p. *)
Lemma reduce h k u : vlevel_wf (width h k) u -> routes h k u ->
  (total h k u <-> val [] u=0 /\
    if val (point h) u<=?bcut h k then hit h k u (ccut h k)
    else wins (h+k) (MarkerCount.tickets h k) u).
Proof.
  intros wf route_. destruct (Nat.leb_spec (val (point h) u) (bcut h k)) as [cheap|heavy].
  - rewrite classify by assumption.
    assert (hit h k u (bcut h k)) by (exists (point h);exact (conj cheap (GuardLimit.high h k))).
    tauto.
  - assert (test:hit h k u (bcut h k) <-> wins (h+k) (MarkerCount.tickets h k) u).
    { rewrite PeakExact.early. change (PeakExact.first h k u \/ val (point h) u<=bcut h k <-> PeakExact.first h k u).
      intuition lia. }
    rewrite <-test. unfold total,hit. rewrite (@PeakSpectrum.total h k u wf),
      (@PeakSpectrum.partial h k u wf heavy),(@GuardRank.reach h k u wf).
    destruct (Nat.eq_dec (val [] u) 0) as [off|ne];[rewrite (@SignalRoute.exact h k u wf off)|];tauto.
Qed.

Lemma none h k u : vlevel_wf (width h k) u -> ~routes h k u ->
  (total h k u <-> axes h k u).
Proof. intros wf no. split;[rewrite classify by assumption;tauto|now apply free_axis]. Qed.

Print Assumptions ceiling.
Print Assumptions price.
Print Assumptions free.
Print Assumptions reduce.
Print Assumptions none.
