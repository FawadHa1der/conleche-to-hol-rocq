(** Exact adaptive query complexity of total collapse in the public
    marker family. No bound on level depth and no origin promise. *)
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

Definition cost h k := if h+k=?1 then 2 else amount h k+3.

Lemma outside h k : 0<h -> 0<k ->
  exists a:machine (amount h k+3),solves h k (total h k) a.
Proof.
  intros pos out. destruct (@TripleLight.light_budget h k pos out) as [b cheap].
  destruct (@TripleHeavy.heavy h k pos out) as [c heavy].
  replace (amount h k+3) with (S (amount h k+2)) by lia.
  exists (query (point h) (fun m=>if m<=?bcut h k then b else c m)).
  intros u wf. cbn [run]. destruct (Nat.leb_spec (val (point h) u) (bcut h k)).
  - now apply cheap.
  - now apply heavy.
Qed.

Theorem optimal h k n : 0<h ->
  ((exists a:machine n,solves h k (total h k) a) <-> cost h k<=n).
Proof.
  intro pos. unfold cost. destruct (Nat.eqb_spec (h+k) 1) as [tiny|many].
  - replace h with 1 by lia. replace k with 0 by lia.
    exact (PeakStaticCost.adaptive_optimum n).
  - destruct k as [|k];[apply LastTotal.exact;lia|].
    split.
    + intros [a ok]. exact (@LastTotal.necessary h (S k) n a pos ltac:(lia) ok).
    + intro le. destruct (@outside h (S k) pos ltac:(lia)) as [a ok].
      destruct (@widen n _ a le) as [b eq]. exists b. intros u wf. rewrite eq. now apply ok.
Qed.

Print Assumptions outside.
Print Assumptions optimal.
