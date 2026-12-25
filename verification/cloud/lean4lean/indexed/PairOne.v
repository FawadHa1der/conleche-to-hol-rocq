(** Two rounds attain the unrestricted adaptive minimum when there
    is exactly one outside coordinate. In round one probe both
    delayed lines. No second-round reply affects any probe choice. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum ZeroFace SparseGate SparseQueries HiddenModel HiddenCount SupportWeight
  WinnerPeak WinnerErase WinnerFocus WinnerWorld WinnerCount WinnerLower WindowCount
  WindowGuard WindowWorld BlindRowMachine BothTotal MarkerWorld PeakCuts
  SignalRoute SignalRouteFast SignalRouteBoard SignalRoutePay SignalRouteGame.
From Joint Require GuardLimit GuardSignal FilterHeavy FilterTotal FilterLight PeakMachine
  DepthSmall DepthFloor DepthTotal EscapePack EscapeLock.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
Local Abbreviation total := PeakMachine.total.
Local Unset Lia Cache.
From Joint Require Import WinnerHeight.
From Joint Require FlatUpper FlatCost FlatZero RangeTotal SignalCap.

From Joint Require Import JointDeepBounds.

From Joint Require Import FlatList.
From Joint Require FlatFixed FlatPrice SignalExact PeakStatic JointFlat.

Local Abbreviation answer := PeakStatic.answer.
From Joint Require Import FilterHit JointFlatList.
From Joint Require GuardRank GuardCover GuardFocus MarkerCount MarkerSplit
  PeakSpectrum FilterReuse JointDeepRows.

From Joint Require FilterBudget PeakBatch.
From Joint Require PeakStep PeakInterpolate PeakCount FilterCount WinnerLower DeepRoster.
Local Abbreviation bcut h := (S (width h 1)).
Local Abbreviation ccut h := (S (bcut h)).
Local Abbreviation point := GuardLimit.point.
Local Abbreviation amount h := (MarkerSplit.charge h 1).
Local Abbreviation lo h z := (GuardCover.readout h 1 (false,z)).
Local Abbreviation hi h z := (PeakBatch.ask h 1 (false,z)).
From Joint Require Import OneUpperCore.
From Joint Require TripleAsk TripleRow TriplePack DepthRay DepthRows WindowExact WindowExactCount.
From Joint Require Import PairOneLists.
From Joint Require PairOneSide Phases.

Lemma cheap h q u j : vlevel_wf (width h 1) u -> bcut h<q -> j<=1 ->
  val (line h 1 j q) u<=bcut h -> (total h 1 u <-> val [] u=0).
Proof.
  intros wf cap le ok. rewrite (@classify h 1 u wf).
  destruct (@DepthRay.free h 1 j q u ltac:(lia)) as [free eq].
  split;[tauto|intro zero]. split;[exact zero|]. split.
  - apply (@route_hit h 1 u _ j free). lia.
  - split;[apply (@route_hit h 1 u _ j free);lia|right;now exists j].
Qed.

Theorem decode h q u : 0<h -> vlevel_wf (width h 1) u ->
  DepthRay.safe h 1 q u -> bcut h<q ->
  let y:=val (line h 1 0 q) u in let m:=val (line h 1 1 q) u in
  (result (choose h q y m) u=true <-> total h 1 u).
Proof.
  intros pos wf safe cap y m. unfold choose.
  destruct ((q<=?y)&&(q<=?m)) eqn:both.
  - rewrite andb_true_iff,!Nat.leb_le in both. rewrite bare_read.
    symmetry. apply DepthRay.none;[exact wf|]. intros (j & le & free).
    apply (proj2 (@DepthRay.price h 1 j q u le safe)) in free.
    assert (j=0 \/ j=1) by lia. unfold y,m in both. destruct H as [->| ->];lia.
  - rewrite andb_false_iff,!Nat.leb_gt in both.
    destruct ((m<=?bcut h)||(y<=?bcut h)) eqn:small.
    + rewrite orb_true_iff,!Nat.leb_le in small. rewrite origin_read.
      symmetry. destruct small as [mark|side_].
      * exact (@cheap h q u 1 wf cap ltac:(lia) mark).
      * exact (@cheap h q u 0 wf cap ltac:(lia) side_).
    + rewrite orb_false_iff,!Nat.leb_gt in small.
      destruct (Nat.ltb_spec m q) as [free|blocked].
      * destruct (@DepthRay.free h 1 1 q u free) as [route_ eq]. rewrite top_base in eq.
        assert (path:routes h 1 u) by (exists 1;auto).
        rewrite (@DepthRay.reduce h 1 u wf path).
        assert (cost:bcut h<val (point h) u) by (unfold m in *;lia).
        rewrite (proj2 (Nat.leb_gt _ _) cost).
        apply marked_read;[assumption|unfold width in cap;lia].
      * rewrite outside_read. symmetry. apply PairOneSide.outside_route;auto;lia.
Qed.

Definition first h q := [line h 1 0 q;line h 1 1 q].
Definition next h q (rs:list nat) := choose h q (nth 0 rs 0) (nth 1 rs 0).

Theorem upper h D : 0<h -> S (width h 1)<=D ->
  Phases.two h 1 D (amount h+2) (S (S D)).
Proof.
  intros pos deep. set (q:=S (S D)).
  exists (first h q),(fun rs=>fst (next h q rs)),(fun rs=>snd (next h q rs)).
  split.
  - unfold first,q. constructor;[apply line_ok;lia|]. constructor;[apply line_ok;lia|constructor].
  - split.
    + intro rs. unfold next. destruct (@shape h q (nth 0 rs 0) (nth 1 rs 0) pos
        ltac:(unfold q;lia)) as [len ok].
      split;[cbn [first length];lia|exact ok].
    + intros u wf dep.
      assert (safe:DepthRay.safe h 1 q u).
      { replace q with (DepthRay.height h 1 D) by (unfold q,DepthRay.height;lia).
        now apply DepthRay.ceiling. }
      exact (@decode h q u pos wf safe ltac:(unfold q;lia)).
Qed.

Print Assumptions cheap.
Print Assumptions decode.
Print Assumptions upper.
