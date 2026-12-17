(** All guarded persistent and scratch CLevels payloads are narrow
    on entry to aux_rule_fire. This argument uses the actual prefix
    and is independent of any handoff or post-worker typed readback. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLAbiLayout AguaLArenaPool AguaLArenaUniverseListPhysical AguaLArenaPoolReadback
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingTempListPiScratch AguaLPendingTempListPiCells AguaLPendingTempListPiGeometry
  AguaLPendingTempListPiCursor AguaLPendingTempListPiBoundary AguaLPendingTempListPiTrace
  AguaLPendingTempHandles AguaLPendingTempListScratchFresh AguaLPendingTempListFresh AguaLPendingTempListRead
  AguaLPendingRuleStartHighCells AguaLPendingRuleStartLow AguaLPendingRuleStartTier
  AguaLPendingTempListAfterFrontierShape.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLAbiLayout AguaLArenaPool AguaLArenaUniverseListPhysical AguaLArenaPoolReadback
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingTempListPiScratch AguaLPendingRuleStartHighCells.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleStartLists.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque AguaCheckerSourceProgram abiFuelM W U.
Definition Strong m i o n := Geometry m i o n /\ Fit m o n.
Lemma stable_row : AguaLPendingTempListPiBoundary.Frame Strong.
Proof.
  intros m t i o n Top Eq Array [Bounds All]. split.
  - exact (AguaLPendingTempListPiGeometry.same _ _ _ _ _ Top Eq Array Bounds).
  - exact (stable _ _ Array _ _ All).
Qed.
Section Actual.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Lemma fresh : Fresh input pins Strong.
Proof.
  intros owner k outputs args s vs t i o n Allowed Path Eval Run Insert High Nonempty.
  pose proof (AguaLPendingTempListPiCursor.fresh input pins _ _ _ _ _ _ _ _ _ _
    Allowed Path Eval Run Insert High Nonempty) as GeometryHere.
  split; [exact GeometryHere|].
  apply (proj2 (payload _ _ _ (AguaLPendingTempListPiCells.inside _ _ _ _ High GeometryHere))).
  exact (AguaLPendingTempListScratchFresh.all input pins _ _ _ _ _ _ _ _ Allowed Path Eval Insert).
Qed.
Lemma steps : AguaLPendingTempListPiTrace.Steps input pins Strong.
Proof.
  intros owner k c s r t i o n Allowed Path Run Top Move Row [Bounds All].
  split; [exact (AguaLPendingTempListPiGeometry.advance _ _ _ _ _ Move Bounds)|].
  exact (primary input pins _ _ _ _ _ _ Allowed Path Run i o n Top Row Bounds All).
Qed.
Lemma scratch owner k c s :
  At owner k c s -> AguaLPendingTempListAfterFrontierShape.isolated owner = false ->
  poolTier (poolTop (heap s)) = W 1 ->
  forall i, U i < U (count (constructorSchema CLevels) (heap s) (W 1)) ->
  Forall AguaLPendingTempHandles.Low (universeListRecord (heap s) (W 1) i).
Proof.
  intros Path Main High i Count.
  set (o := field (constructorSchema CLevels) (heap s) (W 1) i (W 0)).
  set (n := field (constructorSchema CLevels) (heap s) (W 1) i (W 1)).
  change (AguaLPendingTempListFresh.Payload (heap s) o n).
  destruct (X64Words.eqb n (W 0)) eqn:Zero.
  - apply X64Words.eqb_spec in Zero. rewrite Zero.
    unfold AguaLPendingTempListFresh.Payload,poolWords. rewrite zero_unsigned. constructor.
  - destruct (AguaLPendingTempListPiTrace.reached input pins Strong stable_row fresh steps
      _ _ _ _ Path Main High i o n (conj Count (conj eq_refl eq_refl))
      (proj1 (X64Words.eqb_false _ _) Zero)) as [Room Fit0].
    exact (proj1 (payload _ _ _ (AguaLPendingTempListPiCells.inside _ _ _ _ High Room)) Fit0).
Qed.
Theorem lists k c s :
  At "aux_rule_fire" k c s -> AguaLPendingTempListRead.Lists (heap s).
Proof.
  intros Path u i Width _ Count.
  pose proof (U_range u).
  destruct (Z.eq_dec (U u) 0) as [Low|High].
  - assert (u = W 0) by (apply U_injective; now rewrite zero_unsigned). subst u.
    exact (AguaLPendingRuleStartLow.persistent input pins _ _ _ _ Path eq_refl i Count).
  - assert (u = W 1) by (apply U_injective;rewrite one_unsigned;lia). subst u.
    exact (scratch _ _ _ _ Path eq_refl
      (AguaLPendingRuleStartTier.high input pins _ _ _ Path) i Count).
Qed.
End Actual.
End AguaLPendingRuleStartLists.
