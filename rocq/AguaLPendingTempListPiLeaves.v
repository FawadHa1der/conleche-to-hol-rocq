(** Additional sufficient conditions for the promotion result.
    The tables cover only successful wrapper calls from pl_arm.
    The input premise covers only direct, untagged elements of
    the loop feeding the actual nonempty persistent insertion. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots
  AguaLArenaPromotionList AguaLFrontPoolRoom AguaLAbiLayout AguaLPendingLqPath
  AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLPendingPinReadLevel
  AguaLPendingSliceCopies AguaLPendingSlicePromote AguaLPendingSliceArmSite
  AguaLPendingSliceBounds AguaLPendingSliceBypass
  AguaLPendingTempListAfterPiTier AguaLPendingTempListAfterPiHigh
  AguaCheckerSourceProgram AguaCheckerSourcePart040
  AguaLPendingSliceRows AguaLPendingSliceIntern AguaLPendingTempListAfterCells
  AguaLPendingTempListAfterPiPaths AguaLPendingTempListAfterPiCopy
  AguaLPendingTempListAfterPiLoop AguaLPendingTempListFresh AguaLPendingTempHandles.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots
  AguaLArenaPromotionList AguaLFrontPoolRoom AguaLAbiLayout AguaLPendingLqPath
  AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLPendingSliceCopies AguaLPendingSliceBounds.
Import AguaLPendingSliceRows AguaLPendingSliceIntern AguaLPendingTempListAfterCells
  AguaLPendingTempListFresh AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
From ConLeche Require Import AguaLPendingTempListAfterPi AguaLPendingTempListPiWalk
  AguaLPendingTempListPiArm AguaLPendingTempListAfterPiArm AguaLPendingSlicePromote.
Module AguaLPendingTempListPiLeaves.
Module A := AguaLPendingTempListPiArm.
Module V := AguaLPendingTempListPiWalk.
Module L := AguaLPendingTempListAfterPiLoop.
Module R := AguaLPendingTempListAfterPiPaths.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U abiFuelM invoke exec run.
Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Definition Tables := A.Tables abiFuelM (loaded input pins).
Definition Inputs final :=
  forall k outputs args s replies t i o n start vs out base initial values after,
    At "pi_ls" (Datatypes.S k) (Call outputs "intern_ls" args) s ->
    evalArgs args s = Ok [o;n] ->
    invoke P (exec P k) "intern_ls" [o;n] s = Ok (replies,t) ->
    Inserted k Ls (heap s) "ls_push" [] i o n ->
    Pick final Ls i o n -> Inside o n -> n <> W 0 ->
    R.Produced input pins k start vs out base initial values after (heap s) o n ->
    V.Inputs (Datatypes.S k) (locals start 0) (locals start 2) n base (heap start).
Theorem remaining final :
  Tables -> Inputs final -> AguaLPendingTempListAfterPi.Remaining input pins final.
Proof.
  intros Stores InRange k outputs args s replies t i o n start vs out base initial values after
    Path Args Run Insert End Room Nonempty Actual.
  pose proof (InRange k outputs args s replies t i o n start vs out base initial values after
    Path Args Run Insert End Room Nonempty Actual) as Width.
  destruct (proj1 Actual) as (Site & B0 & N0 & Loop & Tier & Space).
  apply (V.narrow input pins abiFuelM Stores (Datatypes.S k) (locals start 0) (locals start 2)
    n base (heap start) vs out);[|exact Tier|exact Space|exact Loop|exact Width].
  unfold V.Started. rewrite <- B0,<- N0.
  exact (@Descend _ _ _ _ _ _ _ _ _ _ [locals start 0;locals start 2;locals start 3;locals start 4] _
    Site eq_refl L.code).
Qed.
End Loaded.
End AguaLPendingTempListPiLeaves.
Print Assumptions AguaLPendingTempListPiLeaves.remaining.
