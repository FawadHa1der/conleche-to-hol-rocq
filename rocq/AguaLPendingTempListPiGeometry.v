(** Scratch geometry holds unconditionally at every ordinary reached
    site. The independent width proof needs only values freshly passed
    to an actual insertion and nonconstant writes actually intersecting
    a currently live high slice. No postulated table or frontier bounds. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLAbiLayout AguaLArenaPool
  AguaLArenaPoolPrefix AguaLArenaUniverseListPhysical AguaLPendingLqPath
  AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLPendingTempListAfterFrontierShape
  AguaLPendingTempListPiScratch AguaLPendingTempListPiMove AguaLPendingTempListPiCells
  AguaLPendingTempListPiCursor AguaLPendingTempListPiBoundary AguaLPendingTempListPiTrace
  AguaLPendingTempListPiWrites AguaLPendingTempListPiRows.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLArenaPool
  AguaLArenaPoolPrefix AguaLArenaUniverseListPhysical AguaLPendingLqPath
  AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLPendingTempListPiScratch.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiGeometry.
Module C := AguaLPendingTempListPiCells.
Module B := AguaLPendingTempListPiBoundary.
Module T := AguaLPendingTempListPiTrace.
Module R := AguaLPendingTempListPiRows.
Local Opaque abiFuelM U W.
Lemma same : B.Frame Geometry.
Proof. intros m t i o n _ Eq _. unfold Geometry. rewrite Eq. exact (fun x => x). Qed.
Lemma advance m t i o n :
  AguaLPendingTempListPiMove.Advance m t ->
  Geometry m i o n -> Geometry t i o n.
Proof. intros [_ Step] [Lower End]. exact (conj Lower (Z.le_trans _ _ _ End Step)). Qed.
Lemma stable : B.Frame Both.
Proof.
  intros m t i o n Top Eq Array [Bounds All].
  pose proof (C.payload m i o n (C.inside m i o n Top Bounds)) as Before.
  pose proof (C.payload t i o n (C.inside m i o n Top Bounds)) as After.
  split;[exact (same _ _ _ _ _ Top Eq Array Bounds)|].
  exact (proj1 After (C.stable m t Array o n (proj2 Before All))).
Qed.
Section Actual.
Variables input pins : list X64Words.byte.
Lemma movement : T.Steps input pins Geometry.
Proof.
  intros owner k c s r t i o n _ _ _ _ Move _.
  exact (advance _ _ _ _ _ Move).
Qed.
Theorem reached owner k c s :
  site abiFuelM (loaded input pins) owner k c s ->
  AguaLPendingTempListAfterFrontierShape.isolated owner = false ->
  Valid Geometry (heap s).
Proof.
  exact (T.reached input pins Geometry same (AguaLPendingTempListPiCursor.fresh input pins)
    movement _ _ _ _).
Qed.
Theorem live k s i : R.Selected input pins k s i ->
  PoolSliceLive (heap s) (R.cell (heap s) i 0) (R.cell (heap s) i 1).
Proof.
  intros (Path & _ & _ & _ & _ & High & [_ Count] & Nonempty).
  destruct (reached _ _ _ _ Path eq_refl High i (R.cell (heap s) i 0)
    (R.cell (heap s) i 1) (conj Count (conj eq_refl eq_refl)) Nonempty) as [Start End].
  exact (conj End (or_intror (or_introl Start))).
Qed.
Lemma fresh : Fresh input pins Payload -> Fresh input pins Both.
Proof.
  intros New owner k outputs args s vs t i o n A P E R0 I H N. split.
  - exact (AguaLPendingTempListPiCursor.fresh input pins _ _ _ _ _ _ _ _ _ _ A P E R0 I H N).
  - exact (New _ _ _ _ _ _ _ _ _ _ A P E R0 I H N).
Qed.
Lemma steps : Stores input pins -> T.Steps input pins Both.
Proof.
  intros Store owner k c s r t i o n Allowed Path Run Top Move Row [Bounds All].
  pose proof (C.inside _ _ _ _ Top Bounds) as Inside.
  split;[exact (advance _ _ _ _ _ Move Bounds)|].
  apply (proj1 (C.payload _ _ _ _ Inside)).
  exact (AguaLPendingTempListPiWrites.primary input pins Store _ _ _ _ _ _ Allowed Path Run
    i o n Top Row Bounds (proj2 (C.payload _ _ _ _ Inside) All)).
Qed.
Theorem rows : Fresh input pins Payload -> Stores input pins -> R.Rows input pins.
Proof.
  intros New Store k s i Selected. split;[exact (live k s i Selected)|].
  destruct Selected as (Path & _ & _ & _ & _ & High & [_ Count] & Nonempty).
  exact (proj2 (T.reached input pins Both stable (fresh New) (steps Store) _ _ _ _ Path eq_refl
    High i (R.cell (heap s) i 0) (R.cell (heap s) i 1)
    (conj Count (conj eq_refl eq_refl)) Nonempty)).
Qed.
End Actual.
End AguaLPendingTempListPiGeometry.
Print Assumptions AguaLPendingTempListPiGeometry.reached AguaLPendingTempListPiGeometry.live
  AguaLPendingTempListPiGeometry.rows.
