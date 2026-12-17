(** For ordinary primitive steps CTL[0] never retreats or changes tier. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLInlineBody AguaLBceLoads AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAlloc0
  AguaLArenaScratchResetCode AguaLProtectedControlCell AguaLProtectedArray
  AguaLPendingLqPath AguaLPendingLqReset AguaLPendingSliceRows
  AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLPendingSliceBypass
  AguaLPendingSliceWrites AguaLPendingSliceBounds AguaLPendingSliceCapacity
  AguaLPendingTempListAfterTier AguaLPendingTempListAfterFrontier
  AguaLPendingTempListAfterFrontierBase AguaLPendingTempListAfterFrontierReset
  AguaLArenaPoolAddress AguaLArenaWriteRecordValue AguaLFrontPoolRoom
  AguaLPendingTempListPiArmCursor AguaLPendingTempListPiDiv AguaLPendingTempListPiBase
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLBceLoads AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAlloc0 AguaLArenaScratchResetCode
  AguaLProtectedControlCell AguaLProtectedArray AguaLPendingLqPath
  AguaLPendingSliceRows AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingSliceWrites AguaLPendingSliceBounds AguaLPendingSliceCapacity
  AguaLArenaPoolAddress AguaLArenaWriteRecordValue AguaLFrontPoolRoom.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiMove.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram abiFuelM W U X64Words.eqb add set64.
Definition Advance m t :=
  poolTier (poolTop t) = poolTier (poolTop m) /\ U (poolTop m) <= U (poolTop t).
Lemma simple k c s r t :
  ordinary c = true -> exec P (Datatypes.S k) c s = Ok (r,t) ->
  Advance (heap s) (heap t).
Proof.
  unfold ordinary. intros Clear Run. apply andb_true_iff in Clear as [Top _].
  assert (Eq : poolTop (heap t) = poolTop (heap s)).
  { exact (exec_control_preserved (W 0) (fun _ => false) P (Datatypes.S k)
      ltac:(intros fn fd Bad;discriminate) c s r t Top Run). }
  unfold Advance. rewrite Eq. exact (conj eq_refl (Z.le_refl _)).
Qed.
Section Actual.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Local Notation limits := (AguaLPendingTempListAfterTier.limits input pins).
Lemma start owner k b d s x y :
  writer owner = true ->
  At owner (Datatypes.S k) (St64 1 (Const (W 0)) (Binary BAdd b d)) s ->
  evalE b s = Ok x -> evalE d s = Ok y ->
  Capacity (heap s) -> U (poolTop (heap s)) <= U x.
Proof.
  intros Allowed Path Base Size Cap.
  destruct (AguaLPendingTempListPiBase.cases _ Allowed) as [Cold|[Arm|[Div|Rest]]].
  - rewrite (AguaLPendingTempListAfterFrontierBase.reached input pins
      _ _ _ _ Path Cold b d x eq_refl Base). apply Z.le_refl.
  - rewrite (AguaLPendingTempListPiArmCursor.reached input pins
      _ _ _ _ Path Arm b d x eq_refl Base). apply Z.le_refl.
  - exact (AguaLPendingTempListPiDiv.reached _ _ _ _ _ _ Path Div
      b d x y eq_refl Base Size Cap).
  - rewrite (AguaLPendingTempListPiBase.reached input pins
      _ _ _ _ Path Rest b d x eq_refl Base). apply Z.le_refl.
Qed.
Lemma commit owner k a i e s r t :
  safe owner (St64 a i e) = true ->
  At owner (Datatypes.S k) (St64 a i e) s ->
  exec P (Datatypes.S k) (St64 a i e) s = Ok (r,t) ->
  isolated owner = false -> Advance (heap s) (heap t).
Proof.
  intros Safe Path Run Main.
  cbn [safe] in Safe. apply orb_true_iff in Safe as [Simple|Change].
  { exact (simple _ _ _ _ _ Simple Run). }
  apply andb_true_iff in Change as [Allowed Update].
  destruct i as [w|x|op l d|z j|z j|z|z|cmp l d|data j|g|z tier j|z tier|source j|z tier j|z tier j high]; try discriminate Update.
  destruct e as [q|x|op b d|z j|z j|z|z|cmp l d|data j|g|z tier j|z tier|source j|z tier j|z tier j high]; try discriminate Update.
  destruct op; try discriminate Update. cbn [publish] in Update.
  apply andb_true_iff in Update as [Array Index]. apply Nat.eqb_eq in Array.
  apply X64Words.eqb_spec in Index. subst w a.
  rewrite exec_unroll in Run. cbn [step evalE bind] in Run.
  destruct (evalE b s) as [x|err] eqn:Base; cbn [bind] in Run; [|discriminate].
  destruct (evalE d s) as [y|err] eqn:Size; cbn [bind] in Run; [|discriminate].
  destruct (bound (W 0) (words (heap s) (tier0 1))) eqn:Inside;[|discriminate].
  injection Run as N Last. subst t.
  pose proof (AguaLPendingSliceCapacity.reached input pins limits _ _ _ _ Path Main) as Old.
  pose proof (start _ _ _ _ _ _ _ Allowed Path Base Size Old) as Before.
  destruct (limits owner k b d s x y Allowed Path Base Size Old) as [Tag Room].
  pose proof (pool_room_small _ _ _ (proj1 Old) Room) as Bound.
  assert (Eq : poolTop (set64 (heap s) (tier0 1) (W 0) (add x y)) = add x y).
  { apply read_word_here. exact Inside. }
  cbn [heap setHeap]. unfold Advance. rewrite Eq,(pool_slice_tier _ _ Bound),
    (pool_slice_add_unsigned _ _ Bound). split;[exact Tag|].
  pose proof (U_range y). lia.
Qed.
End Actual.
End AguaLPendingTempListPiMove.
Print Assumptions AguaLPendingTempListPiMove.simple AguaLPendingTempListPiMove.commit.
