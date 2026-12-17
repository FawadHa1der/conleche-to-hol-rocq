(** The unresolved premise now concerns the actual promote_l
    replies within the specific completed recursive loop which led
    to the reached successful nonempty persistent insertion.
    Nothing here infers their width from execution alone: promote_l
    can pass through its input and can return a memoized value. *)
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
Module AguaLPendingTempListAfterPi.
Local Notation P := AguaCheckerSourceProgram.
Module L := AguaLPendingTempListAfterPiLoop.
Module C := AguaLPendingTempListAfterPiCopy.
Module R := AguaLPendingTempListAfterPiPaths.
Local Opaque AguaCheckerSourceProgram W U abiFuelM exec invoke run set64 bound add.
Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Definition Remaining final :=
  forall k outputs args s replies t i o n start vs out base initial values after,
    At "pi_ls" (Datatypes.S k) (Call outputs "intern_ls" args) s ->
    evalArgs args s = Ok [o;n] ->
    invoke P (exec P k) "intern_ls" [o;n] s = Ok (replies,t) ->
    Inserted k Ls (heap s) "ls_push" [] i o n ->
    Pick final Ls i o n -> Inside o n -> n <> W 0 ->
    R.Produced input pins k start vs out base initial values after (heap s) o n ->
    L.Narrow (Datatypes.S k) (locals start 0) (locals start 2) n base (heap start).
Lemma transfer k start vs out base initial values after m o n :
  R.Produced input pins k start vs out base initial values after m o n ->
  L.Narrow (Datatypes.S k) (locals start 0) (locals start 2) n base (heap start) ->
  Payload m o n.
Proof.
  intros (Parent & Path & Header & Run & Off & Last) Width.
  destruct Parent as (Site & Base & Len & Completed & Tier & Room).
  pose proof (proj2 (L.copy _ _ _ _ _ _ _ _ Tier Room Completed Width)) as Filled.
  pose proof (proj1 (AguaLPendingTempListAfterPiTier.capacity input pins _ _ _ _ Path eq_refl))
    as Small.
  subst m o. unfold Payload.
  rewrite (words_same (heap after) _ (hd (W 0) values) n).
  - apply (C.copy k initial values after base n Run Small Tier Room).
    rewrite Header. exact (C.filled_after_header _ _ _ _ Filled).
  - intro u. apply words_set64_other. discriminate.
Qed.
Theorem payload k outputs args s replies t i o n final :
  Remaining final ->
  At "pi_ls" (Datatypes.S k) (Call outputs "intern_ls" args) s ->
  evalArgs args s = Ok [o;n] ->
  invoke P (exec P k) "intern_ls" [o;n] s = Ok (replies,t) ->
  Inserted k Ls (heap s) "ls_push" [] i o n ->
  Pick final Ls i o n -> Inside o n -> n <> W 0 ->
  Payload (heap s) o n.
Proof.
  intros Rest Path Args Run New End Room Nonempty.
  destruct (R.source _ _ _ _ _ _ _ _ Path Args)
    as (start & vs & out & base & initial & values & after & Actual).
  exact (transfer _ _ _ _ _ _ _ _ _ _ _ Actual
    (Rest k outputs args s replies t i o n start vs out base initial values after
      Path Args Run New End Room Nonempty Actual)).
Qed.
End Loaded.
End AguaLPendingTempListAfterPi.
Print Assumptions AguaLPendingTempListAfterPi.transfer
  AguaLPendingTempListAfterPi.payload.
