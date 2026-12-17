(** Boundaries of the ordinary execution. A reset kills every scratch
    row, a low allocation leaves the high tier alone, and a miss on
    intern_ls adds exactly its actual argument pair. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLAbiLayout AguaLAbiInitialHeap AguaLPresizeLoaded
  AguaLInlineBody AguaLBceLoads AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaPool AguaLArenaPoolAlloc0 AguaLArenaSlots
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaScratchResetCode AguaLArenaScratchResetMemory
  AguaLArenaScratchResetNameControl AguaLArenaScratchResetInvoke
  AguaLPendingLqPath AguaLPendingLqReset AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingSliceWrites AguaLPendingSlicePoolTier AguaLPendingSliceCapacity
  AguaLPendingSliceBypass AguaLPendingTempListAfterTier AguaLPendingTempListAfterTrace
  AguaLPendingTempListAfterFrontierShape AguaLPendingTempListAfterPiCopy
  AguaLPendingTempListPiPromote AguaLPendingTempListPiScratch AguaLPendingTempListPiAppend
  AguaLPendingTempListPiIntern AguaLPendingTempListPiShape AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLAbiInitialHeap AguaLPresizeLoaded
  AguaLBceLoads AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaPool AguaLArenaPoolAlloc0 AguaLArenaSlots
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaScratchResetCode AguaLArenaScratchResetMemory
  AguaLArenaScratchResetNameControl AguaLArenaScratchResetInvoke
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingSliceCapacity AguaLPendingTempListPiScratch.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiBoundary.
Local Notation P := AguaCheckerSourceProgram.
Module A := AguaLPendingTempListPiAppend.
Module I := AguaLPendingTempListPiIntern.
Module T := AguaLPendingTempListAfterTrace.
Module D := AguaLPendingTempListPiShape.
Module G := AguaLPendingTempListAfterFrontierShape.
Definition Frame (M : Mark) := forall m t i o n,
  poolTier (poolTop m) = W 1 -> poolTop t = poolTop m ->
  words t (Tiered 0 true) = words m (Tiered 0 true) -> M m i o n -> M t i o n.
Lemma member : In 41 scratchCounts.
Proof. cbn [scratchCounts List.In]. repeat (first [left;reflexivity|right]). Qed.
Lemma initial input pins M : Valid M (loaded input pins).
Proof.
  intros _ i o n [Count _].
  assert (Empty : count (constructorSchema CLevels) (loaded input pins) (W 1) = W 0).
  { unfold loaded,count,initialHeap,readWord. apply load_heap_zero. }
  rewrite Empty,zero_unsigned in Count. pose proof (U_range i). lia.
Qed.
Local Opaque AguaCheckerSourceProgram abiFuelM W U X64Words.eqb add set64.
Section Actual.
Variables input pins : list X64Words.byte.
Variable M : Mark.
Hypothesis Keep : Frame M.
Local Notation At := (site abiFuelM (loaded input pins)).
Local Notation limits := (AguaLPendingTempListAfterTier.limits input pins).
Lemma specialized k owner outputs f args s values replies t :
  isolated owner = false -> isolated f = true ->
  At owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) ->
  Valid M (heap s) -> Valid M (heap t).
Proof.
  intros Main Only Path Args Run Good.
  pose proof (AguaLPendingSliceCapacity.reached input pins limits _ _ _ _ Path Main) as Old.
  pose proof (AguaLPendingSliceCapacity.outside input pins _ _ _ _ Path Main) as Select.
  cbn [safe] in Select. unfold dispatch in Select. rewrite Only in Select.
  change ((AguaLPendingSliceWrites.phase f && false) || Nat.eqb (List.length args) 1 = true) in Select.
  rewrite andb_false_r in Select.
  change (Nat.eqb (List.length args) 1 = true) in Select.
  rewrite <- (@AguaLInlineBody.eval_args_length args s values Args) in Select.
  destruct values as [|v [|extra rest]]; try discriminate Select.
  unfold isolated in Only. apply orb_true_iff in Only as [Name|Name];
    apply String.eqb_eq in Name; subst f.
  - destruct (scratch_reset_success _ _ _ _ _ _ AguaLPendingLqReset.reset_code Run)
      as (_ & End & Room). subst t. intros _ i o n [Live _].
    unfold count in Live. cbn [heap setHeap] in Live.
    rewrite A.index,(scratch_reset_control_zero _ _ 41 member ltac:(lia) Room),
      zero_unsigned in Live. pose proof (U_range i). lia.
  - intros High i o n Row Nonempty.
    pose proof (AguaLPendingSlicePoolTier.alloc _ _ _ _ _ Run (proj1 Old)) as Tier.
    assert (Before : poolTier (poolTop (heap s)) = W 1) by exact (eq_trans (eq_sym Tier) High).
    refine (Keep _ _ _ _ _ Before (AguaLPendingTempListPiPromote.alloc _ _ _ _ _ Run Before)
      _ (Good Before i o n (I.other_rows _ "pool_alloc0" _ _ _ _ eq_refl Run i o n Row) Nonempty)).
    assert (Code : lookup P "pool_alloc0" = Some exactPoolAlloc0).
    { rewrite pool_alloc0_literal. exact AguaLPendingSliceBypass.allocCode. }
    destruct (pool_alloc0_success _ _ _ _ _ _ _ Code Run) as [_ Facts].
    rewrite (alloc0_memory _ _ _ _ Facts).
    unfold alloc0Mem,alloc0Header. destruct (alloc0Low _);apply words_set64_other;discriminate.
Qed.
Hypothesis New : Fresh input pins M.
Theorem closed k owner outputs f args s values replies t :
  G.isolated owner = false -> G.isolated f = true -> D.dispatch owner f args = true ->
  At owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) ->
  Valid M (heap s) -> Valid M (heap t).
Proof.
  intros Main Only Checked Path Args Run Good.
  unfold AguaLPendingTempListAfterFrontierShape.isolated in Only.
  apply orb_true_iff in Only as [Internal|Reset].
  2: exact (specialized _ _ _ _ _ _ _ _ _ (G.open_site _ Main) Reset Path Args Run Good).
  destruct (I.unchanged _ _ _ _ _ _ Internal Run) as [Top Array].
  intros High i o n Row Nonempty. rewrite Top in High.
  refine (Keep _ _ _ _ _ High Top Array _).
  unfold D.dispatch in Checked. apply andb_true_iff in Checked as [Push Allowed].
  destruct (String.eqb f "intern_ls") eqn:Is.
  - apply String.eqb_eq in Is. subst f. cbn [negb orb] in Allowed.
    apply andb_true_iff in Allowed as [Name Count].
    rewrite <- (@AguaLInlineBody.eval_args_length args s values Args) in Count.
    destruct values as [|x [|y [|extra rest]]];try discriminate Count.
    destruct (I.result _ _ _ _ _ _ Run i o n Row) as [Prior|(X & Y & Insert)].
    + exact (Good High i o n Prior Nonempty).
    + subst x y. exact (New _ _ _ _ _ _ _ _ _ _ Name Path Args Run Insert High Nonempty).
  - assert (Other : I.other f = true).
    { unfold I.other. rewrite Internal,Is. cbn [orb andb]. rewrite Push. reflexivity. }
    exact (Good High i o n (I.other_rows _ _ _ _ _ _ Other Run i o n Row) Nonempty).
Qed.
End Actual.
End AguaLPendingTempListPiBoundary.
Print Assumptions AguaLPendingTempListPiBoundary.closed AguaLPendingTempListPiBoundary.initial.
