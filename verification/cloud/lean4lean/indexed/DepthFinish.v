(** A free outside ray leaves one slot for the marker price.
    Without one use that slot for the top ray, which returns its
    base price if free. If every ray fails only the axes matter. *)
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

From Joint Require DepthTest.
Local Abbreviation spare := DepthTest.spare.

Definition decide h k q f m (yes:machine (spare h k)) :=
  query [] (fun z=>if z=?0 then if m<=?bcut h k then yes else DepthTest.low h k q f
    else PeakMachine.ignore _ false).

Lemma at_free h k q f u yes : 0<h -> vlevel_wf (width h k) u ->
  DepthRay.safe h k q u -> DepthRows.known h k q u f -> routes h k u ->
  (val (point h) u<=bcut h k -> (run yes u=true <-> hit h k u (ccut h k))) ->
  (run (@decide h k q f (val (point h) u) yes) u=true <-> total h k u).
Proof.
  intros pos wf safe seen free early. rewrite (@DepthRay.reduce h k u wf free).
  cbn [decide run]. destruct (Nat.eqb_spec (val [] u) 0) as [zero|ne].
  - destruct (Nat.leb_spec (val (point h) u) (bcut h k)) as [cheap|dear].
    + rewrite early by assumption. tauto.
    + rewrite (@DepthTest.low_ok h k q f u pos safe seen). tauto.
  - rewrite PeakMachine.ignored. intuition discriminate.
Qed.

Definition branch h k q (axes_test:machine (S (spare h k))) f :=
  match DepthGather.first k q f with
  | Some i=>query (point h) (fun m=>@decide h k q f m (DepthTest.high h k q f i))
  | None=>query (line h k k q) (fun m=>if m<?q then
      @decide h k q f m (PeakMachine.ignore _ true) else axes_test)
  end.

Theorem branch_ok h k q u f (a:machine (S (spare h k))) :
  0<h -> vlevel_wf (width h k) u ->
  DepthRay.safe h k q u -> DepthRows.known h k q u f ->
  (run a u=true <-> axes h k u) ->
  (run (@branch h k q a f) u=true <-> total h k u).
Proof.
  intros pos wf safe seen axis_ok. unfold branch.
  destruct (DepthGather.first k q f) as [i|] eqn:search.
  - destruct (@DepthGather.picked h k q u f i seen search) as [lt [free eq]].
    cbn [run]. apply at_free;try assumption.
    + exists i;split;[lia|assumption].
    + intro. now apply DepthTest.high_ok.
  - cbn [run]. destruct (Nat.ltb_spec (val (line h k k q) u) q) as [cheap|dear].
    + destruct (@DepthRay.free h k k q u cheap) as [free eq].
      rewrite eq,top_base. apply at_free;try assumption.
      * exists k;auto.
      * intro low. rewrite PeakMachine.ignored. split;[intro;apply (@route_hit h k u _ k free)|auto].
        rewrite top_base;lia.
    + rewrite axis_ok. symmetry. apply DepthRay.none;[assumption|].
      exact (@DepthGather.missed h k q u f safe seen search dear).
Qed.

Print Assumptions at_free.
Print Assumptions branch_ok.
