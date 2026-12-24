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

Definition tail_rows h k i f :=
  asks h k (width h k) f (others k i) (FilterBudget.short h k i).
Definition batch h k i f := PeakBatch.pulse h k :: tail_rows h k i f.
Definition spare h k := amount h k+1-2*k.

Lemma budget h k i f : 0<h -> i<k -> length (batch h k i f)<=spare h k.
Proof.
  intros pos lt. pose proof (@FilterBudget.room h k i pos lt) as room.
  unfold FilterBudget.batch in room. cbn [length] in room. rewrite length_map in room.
  pose proof (@price h k (width h k) f _ _ (@short_fit h k i pos lt)).
  destruct (@delete k i lt). unfold spare,batch,tail_rows. cbn [length]. lia.
Qed.

Lemma retain h k i u : i<k -> ccut h k<val (axis (h+i)) u ->
  (hit h k u (ccut h k) <-> val (PeakBatch.pulse h k) u<=ccut h k \/
    wins (width h k) (FilterBudget.short h k i) u).
Proof.
  intros lt high. rewrite (@smaller h k i u lt high).
  split.
  - intros [x [[<-|mem] [cheap _]]];[auto|]. apply in_map_iff in mem as [t [<- yes]].
    right;exists t. split;assumption.
  - intros [cheap|[t [yes cheap]]].
    + exists (PeakBatch.pulse h k);split;[now left|split;[exact cheap|apply PeakBatch.signal]].
    + exists (PeakBatch.ask h k t). split;[right;now apply in_map|].
      split;[exact cheap|apply PeakStep.high;apply filter_In in yes;tauto].
Qed.

Definition accept h k i f g :=
  paid (width h k) f (others k i) || hitb (width h k) (batch h k i f) g.

Lemma accept_ok h k i f g u : 0<h -> i<k -> ccut h k<val (axis (h+i)) u ->
  read h k (width h k) u f k -> true_on u (batch h k i f) g ->
  (accept h k i f g=true <-> hit h k u (ccut h k)).
Proof.
  intros pos lt high logged same. unfold accept.
  rewrite orb_true_iff,(@hit_ok _ _ _ _ same),(@retain h k i u lt high),
    (@exchange h k (width h k) u f _ _ (Nat.lt_0_succ _) (@short_fit h k i pos lt) logged).
  assert (alt:found (width h k) (batch h k i f) u <->
    val (PeakBatch.pulse h k) u<=ccut h k \/ found (width h k) (tail_rows h k i f) u).
  { split.
    - intros [x [[<-|mem] cheap]];[auto|right;now exists x].
    - intros [cheap|[x [mem cheap]]].
      + exists (PeakBatch.pulse h k);split;[now left|assumption].
      + exists x;split;[now right|assumption]. }
  rewrite alt. unfold tail_rows;tauto.
Qed.

Definition finish h k i (f:book) : machine (spare h k) :=
  if snd (f i)<=?ccut h k then PeakMachine.ignore _ true else
    fill (spare h k) (batch h k i f) (fun _=>0) (accept h k i f).

Theorem finish_ok h k i f u : 0<h -> i<k -> route h k i u ->
  read h k (width h k) u f k ->
  (run (finish h k i f) u=true <-> hit h k u (ccut h k)).
Proof.
  intros pos lt free logged. unfold finish. rewrite (@free_value h k _ u f i lt logged free).
  destruct (Nat.leb_spec (val (axis (h+i)) u) (ccut h k)) as [cheap|high].
  - rewrite PeakMachine.ignored. split;[intro;apply (@route_hit h k u _ i free)|auto].
    now rewrite side_base by assumption.
  - destruct (@filled _ _ (fun _=>0) (accept h k i f) u (@budget h k i f pos lt))
      as [g [eq [same _]]]. rewrite eq. now apply accept_ok.
Qed.

Print Assumptions budget.
Print Assumptions retain.
Print Assumptions accept_ok.
Print Assumptions finish_ok.
