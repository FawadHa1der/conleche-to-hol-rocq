(** Pay for all three questions by removing their original tickets.
    This also applies after a costly outside coordinate was pruned. *)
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


Definition indices k := seq 0 k.
Definition others k i := remove Nat.eq_dec i (indices k).
Definition good k js := NoDup js /\ forall j,In j js -> j<k.
Definition fits h k js ts :=
  good k js /\ NoDup ts /\ incl (blocks h k js) ts.
Definition rest h k js ts :=
  filter (fun t=>if in_dec PeakSplit.eqtag t (blocks h k js) then false else true) ts.

Lemma full k : good k (indices k).
Proof. split;[apply seq_NoDup|]. intros j m. apply in_seq in m;lia. Qed.

Lemma single i xs : NoDup xs -> In i xs ->
  NoDup (remove Nat.eq_dec i xs) /\ S (length (remove Nat.eq_dec i xs))=length xs.
Proof.
  induction 1 as [|j xs free nd ih];[contradiction|]. intro mem.
  cbn [remove]. destruct (Nat.eq_dec i j) as [->|ne].
  - now rewrite notin_remove.
  - destruct ih as [ok eq];[destruct mem;congruence || assumption|].
    split;[constructor;[intro hit;apply in_remove in hit;tauto|assumption]|cbn;lia].
Qed.

Lemma delete k i : i<k -> good k (others k i) /\ S (length (others k i))=k.
Proof.
  intro il. unfold others,indices. destruct (@single i (seq 0 k) (seq_NoDup _ _) ltac:(apply in_seq;lia)) as [ok len].
  rewrite length_seq in len. split;[split;[exact ok|]|exact len].
  intros j m. apply in_remove in m as [mem _]. apply in_seq in mem;lia.
Qed.

Lemma all_fit h k : 0<h -> fits h k (indices k) (MarkerCount.tickets h k).
Proof.
  intro pos. split;[apply full|]. split;[apply MarkerCount.distinct|].
  intros t m. apply in_flat_map in m as [j [mem one]].
  apply in_seq in mem. exact (@low_member h k j pos ltac:(lia) _ one).
Qed.

Lemma short_fit h k i : 0<h -> i<k -> fits h k (others k i) (FilterBudget.short h k i).
Proof.
  intros pos il. split;[exact (proj1 (@delete k i il))|].
  split;[apply NoDup_filter,PeakCount.distinct|].
  intros t m. apply in_flat_map in m as [j [mem one]].
  apply in_remove in mem as [mem ne]. apply in_seq in mem. apply filter_In. split.
  - apply PeakStep.inside. exact (@low_member h k j pos ltac:(lia) _ one).
  - exact (@kept h k j i ltac:(lia) il ltac:(lia) _ one).
Qed.

Lemma disjoint h k js : good k js -> NoDup (blocks h k js).
Proof.
  intros [nd ok]. unfold blocks. induction nd as [|j js free nd ih];[constructor|].
  cbn [flat_map]. apply NoDup_app.
  - apply nodup,ok. now left.
  - apply ih. intros;apply ok. now right.
  - intros t m hit. apply in_flat_map in hit as [i [mem use]].
    assert (j=i) by (apply (@different h k _ _ t);auto;apply ok;auto using in_eq,in_cons).
    congruence.
Qed.

Lemma inside h k js ts t : In t (rest h k js ts) <->
  In t ts /\ ~In t (blocks h k js).
Proof. unfold rest. rewrite filter_In. destruct (in_dec _ _ _);intuition discriminate. Qed.

Lemma count h k js ts : fits h k js ts ->
  3*length js + length (rest h k js ts)<=length ts.
Proof.
  intros [ok [nd sub]].
  assert (len:length (blocks h k js)=3*length js).
  { clear. unfold blocks. induction js;[reflexivity|]. cbn [flat_map length].
    rewrite length_app,IHjs. cbn [block length]. lia. }
  rewrite <-len,<-length_app. apply NoDup_incl_length.
  - apply NoDup_app;[now apply disjoint|now apply NoDup_filter|].
    intros t a b. apply inside in b;tauto.
  - intros t m. apply in_app_iff in m as [mem|mem];[now apply sub|apply inside in mem;tauto].
Qed.

Print Assumptions delete.
Print Assumptions all_fit.
Print Assumptions short_fit.
Print Assumptions disjoint.
Print Assumptions count.
