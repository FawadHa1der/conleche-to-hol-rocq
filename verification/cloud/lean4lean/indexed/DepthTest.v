(** For either cut, k fixed side prices leave at most A-k
    further probes once the relevant cut is known. *)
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

From Joint Require TripleLight PeakStatic PeakStaticTwo PeakStaticCost.
Local Abbreviation solves := PeakLower.solves.

From Joint Require TripleTotal.

From Joint Require DepthRay.

From Joint Require DepthGather DepthRows.

Definition spare h k := amount h k-k.
Definition check n d qs := fill n qs (fun _=>0) (hitb d qs).

Lemma exact n d qs u : length qs<=n ->
  (run (check n d qs) u=true <-> found d qs u).
Proof.
  intro le. destruct (@filled n qs (fun _=>0) (hitb d qs) u le) as [g [eq [ok _]]].
  unfold check. rewrite eq. now apply hit_ok.
Qed.

Definition low h k q f := check (spare h k) (h+k)
  (DepthRows.rows h k (h+k) q f (indices k) (MarkerCount.tickets h k)).

Lemma low_ok h k q f u : 0<h -> DepthRay.safe h k q u -> DepthRows.known h k q u f ->
  (run (low h k q f) u=true <-> wins (h+k) (MarkerCount.tickets h k) u).
Proof.
  intros pos [big _] seen. pose proof (@all_fit h k pos) as fit.
  assert (lt:h+k<q) by (unfold width in big;lia).
  unfold low. rewrite (@DepthRows.exchange h k (h+k) q u f _ _ ltac:(lia) lt fit seen).
  apply exact. pose proof (@DepthRows.price h k (h+k) q f _ _ fit) as le.
  unfold indices in le. rewrite length_seq,MarkerCount.count in le. unfold spare,amount,indices. lia.
Qed.

Definition high_rows h k q f i := PeakBatch.pulse h k ::
  DepthRows.rows h k (width h k) q f (others k i) (FilterBudget.short h k i).

Lemma fits_high h k q f i : 0<h -> i<k -> length (high_rows h k q f i)<=spare h k.
Proof.
  intros pos lt. pose proof (@FilterBudget.room h k i pos lt) as room.
  unfold FilterBudget.batch in room. cbn [length] in room. rewrite length_map in room.
  pose proof (@DepthRows.price h k (width h k) q f _ _ (@short_fit h k i pos lt)).
  destruct (@delete k i lt). unfold spare,high_rows. cbn [length]. lia.
Qed.

Definition high h k q (f:nat->nat) i :=
  if f i<=?ccut h k then PeakMachine.ignore (spare h k) true else
  check (spare h k) (width h k) (high_rows h k q f i).

Lemma high_ok h k q f i u : 0<h -> DepthRay.safe h k q u ->
  DepthRows.known h k q u f -> i<k -> route h k i u -> f i=val (line h k i 0) u ->
  (run (high h k q f i) u=true <-> hit h k u (ccut h k)).
Proof.
  intros pos [big _] seen lt free same. unfold high.
  destruct (Nat.leb_spec (f i) (ccut h k)) as [cheap|dear].
  - rewrite PeakMachine.ignored. split;[intro;apply (@route_hit h k u _ i free);lia|auto].
  - rewrite same,side_base in dear by assumption.
    rewrite (@exact _ _ _ u (@fits_high h k q f i pos lt)),(@TripleShort.retain h k i u lt dear),
      (@DepthRows.exchange h k (width h k) q u f _ _ (Nat.lt_0_succ _) big
        (@short_fit h k i pos lt) seen).
    split.
    + intros [x [[<-|mem] cheap]];[auto|right;now exists x].
    + intros [cheap|[x [mem cheap]]].
      * exists (PeakBatch.pulse h k);split;[now left|assumption].
      * exists x;split;[now right|assumption].
Qed.

Print Assumptions exact.
Print Assumptions low_ok.
Print Assumptions fits_high.
Print Assumptions high_ok.
