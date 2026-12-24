(** For positive depth a fixed list also needs one probe whose
    ordinary coordinates all vanish. *)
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
Local Abbreviation solves h k := (DepthTotal.bounded h k 0).

From Joint Require FlatLoud FlatQuiet FlatCost GuardRaise PeakStatic.
Local Abbreviation answer := PeakStatic.answer.

From Joint Require Import FlatList.

Lemma origin h k D qs read : 0<D -> works h k D qs read ->
  exists x,In x qs /\ val x (peak (h+k))=0.
Proof.
  intros high ok. pose proof (@FlatLoud.peak_wf (h+k) (width h k)
    ltac:(unfold width;lia)) as wf.
  set (p:=peak (h+k)).
  assert (yes:run (ask qs read) p=true).
  { rewrite (proj1 (plays _ _ _)). apply (ok p wf ltac:(unfold p;rewrite peak0;lia)).
    apply (@DepthSmall.shallow h k _ wf ltac:(rewrite peak0;lia)).
    split;[apply FlatLoud.silent|]. right;exists k;split;[lia|].
    apply constant. intro t. apply (@SharedLevel.same_eval (h+k));
      [intros;apply SignalRoute.fixed;lia|apply FlatLoud.peak_wf;lia]. }
  assert (no:run (ask qs read) (GuardRaise.shift p)<>true).
  { rewrite (proj1 (plays _ _ _)).
    assert (dep:depth (GuardRaise.shift p)<=D)
      by (unfold GuardRaise.shift,p;cbn [depth];rewrite peak0;lia).
    rewrite (ok _ (@GuardRaise.scoped _ p wf) dep).
    exact (@GuardRaise.fails h k p collapsed (or_introl eq_refl) wf). }
  destruct (@HiddenCount.separate _ (ask qs read) p (GuardRaise.shift p) ltac:(congruence))
    as [x [mem diff]]. rewrite (proj2 (plays _ _ _)) in mem.
  exists x. split;[assumption|]. destruct (Nat.eq_dec (val x p) 0);[assumption|].
  exfalso. apply diff,GuardRaise.unchanged. lia.
Qed.

Definition extra D := if D=?0 then 0 else 1.
Definition cost h k D := if h=?0 then S k else width h k+k+extra D.

Theorem lower h k D qs read : works h k D qs read -> cost h k D<=length qs.
Proof.
  intro ok. unfold cost. destruct (Nat.eqb_spec h 0) as [->|pos].
  - exact (FlatLoud.lower (FlatList.zero ok)).
  - pose proof (@FlatList.disjoint h k) as dis.
    pose proof (@FlatList.cover h k D qs read ltac:(lia) ok) as hit.
    unfold extra. destruct (Nat.eqb_spec D 0) as [->|high].
    + rewrite Nat.add_0_r,<-(@length_seq (width h k+k) 0) at 1.
      apply (@WinnerCount.pack _ _ (tag h k) _ (seq_NoDup _ _)).
      * intros i j x il jl. apply in_seq in il,jl. apply dis;lia.
      * intros i il. apply in_seq in il. apply hit;lia.
    + destruct (le_dec (width h k+k+1) (length qs));[assumption|exfalso].
      destruct (@origin h k D qs read ltac:(lia) ok) as [x [mem off]].
      apply (@EscapePack.tight _ _ _ x dis hit ltac:(lia) mem).
      intros i il used. exfalso. exact (@FlatList.spare h k x ltac:(lia) off i il used).
Qed.

Print Assumptions origin.
Print Assumptions lower.
