(** Transfer the filled scratch slice across the real pool_copy0,
    including its header allocation. No PoolOK or separate no-alias
    premise is needed. The allocator facts and tier prove separation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots
  AguaLArenaPromotionList AguaLFrontPoolRoom AguaLAbiLayout AguaLPendingLqPath
  AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLPendingPinReadLevel
  AguaLPendingSliceCopies AguaLPendingSlicePromote AguaLPendingSliceArmSite
  AguaLPendingSliceBounds AguaLPendingSliceBypass
  AguaLPendingTempListAfterPiTier AguaLPendingTempListAfterPiHigh
  AguaCheckerSourceProgram AguaCheckerSourcePart040
  AguaLArenaPoolAlloc0 AguaLArenaPoolCopy0 AguaLArenaPoolCopy0Loop AguaLArenaPoolCopy0Memory
  AguaLArenaHandleBitOps AguaLPendingTempListCopy AguaLPendingTempListAfterCells
  AguaLPendingTempListFresh AguaLPendingTempHandles.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots
  AguaLArenaPromotionList AguaLFrontPoolRoom AguaLAbiLayout AguaLPendingLqPath
  AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLPendingSliceCopies AguaLPendingSliceBounds.
Import AguaLArenaPoolAlloc0 AguaLArenaPoolCopy0 AguaLArenaPoolCopy0Loop AguaLArenaPoolCopy0Memory
  AguaLArenaHandleBitOps AguaLPendingTempListCopy AguaLPendingTempListFresh AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterPiCopy.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U abiFuelM exec invoke run set64 bound add.
Lemma geometry base n :
  poolTier base = W 1 -> U (poolIndex base) + U n < 1099511627776 ->
  1099511627776 <= U base /\ U base + U n < 2199023255552.
Proof.
  intros High Room. apply (f_equal U) in High. rewrite pool_tier_unsigned,one_unsigned in High.
  pose proof (pool_index_bound base) as Bound. rewrite pool_index_unsigned in Room,Bound.
  pose proof (Z.div_mod (U base) 1099511627776 ltac:(lia)) as Eq. rewrite High in Eq. lia.
Qed.
Lemma headers m n a : words (alloc0Mem m n) (tierA 0 a) = words m (tierA 0 a).
Proof.
  unfold alloc0Mem,alloc0Header. destruct (alloc0Low _);
    apply words_set64_other;discriminate.
Qed.
Lemma filled_after_header m n base value :
  Filled m base n -> Filled (set64 m (tier0 1) (W 0) value) base n.
Proof.
  intros All j Limit. unfold poolRead,readWord.
  rewrite words_set64_other by discriminate. exact (All j Limit).
Qed.
Theorem copy k s vs t base n :
  invoke P (exec P k) "pool_copy0" [base;n] s = Ok (vs,t) ->
  PoolSmall (heap s) ->
  poolTier base = W 1 -> U (poolIndex base) + U n < 1099511627776 ->
  Filled (heap s) base n -> Payload (heap t) (hd (W 0) vs) n.
Proof.
  intros Run Small Tier Room FilledIn.
  destruct (geometry _ _ Tier Room) as [High End].
  destruct (pool_copy0_literal_success _ _ _ _ _ _ _
    AguaLPendingSliceBypass.copyCode AguaLPendingSliceBypass.allocCode Run)
    as (_ & Facts & Returned & Result).
  destruct (pool_alloc0_geometry _ _ _ _ Small Facts) as (Capacity & _ & _ & _).
  assert (LowWords : words (alloc0Mem (heap s) n) (tier0 0) = words (heap s) (tier0 0)).
  { unfold alloc0Mem,alloc0Header. destruct (alloc0Low _);apply words_set64_other;discriminate. }
  rewrite Returned,Result. cbn [hd].
  apply AguaLPendingTempListCopy.payload. intros j Limit.
  assert (Index : U (W j) = j).
  { apply word_constant_value. pose proof (U_range n). lia. }
  assert (Inside : U (W j) < U n) by lia.
  assert (Size : Z.of_nat (List.length (words (heap s) (tier0 0))) < 1099511627776).
  { exact (proj1 Small). }
  rewrite AguaLPendingTempListAfterCells.low_read by
    (rewrite add_unsigned,Index,Z.mod_small by
        (pose proof (U_range (alloc0Q (heap s)));unfold wordModulus in *;lia);lia).
  rewrite (cp0W_original_payload (alloc0Mem (heap s) n) (alloc0Q (heap s)) base n (W j)
      ltac:(rewrite LowWords;exact Capacity)
      ltac:(rewrite LowWords;exact Size) High End Inside).
  unfold poolRead,readWord. rewrite headers. exact (FilledIn j Limit).
Qed.
End AguaLPendingTempListAfterPiCopy.
Print Assumptions AguaLPendingTempListAfterPiCopy.copy.
