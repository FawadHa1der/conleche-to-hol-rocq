(** Local movement of the persistent cursor. The low-tier base and
    remaining capacity are recovered on the same loaded path. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLInlineBody AguaLBceLoads AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAlloc0
  AguaLArenaScratchResetCode AguaLProtectedControlCell AguaLProtectedArray
  AguaLPendingLqPath AguaLPendingLqReset AguaLPendingSliceRows
  AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLPendingSliceBypass
  AguaLPendingSliceWrites AguaLPendingSliceBounds AguaLPendingSliceCapacity
  AguaLPendingTempListAfterTier AguaLPendingTempListAfterFrontier
  AguaLPendingTempListAfterFrontierBase AguaLPendingTempListAfterFrontierReset
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLBceLoads AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAlloc0 AguaLArenaScratchResetCode
  AguaLProtectedControlCell AguaLProtectedArray AguaLPendingLqPath
  AguaLPendingSliceRows AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingSliceWrites AguaLPendingSliceBounds AguaLPendingSliceCapacity
  AguaLPendingTempListAfterFrontier.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterFrontierMove.
Local Notation P := AguaCheckerSourceProgram.
Lemma reset_simple : simple (body exactScratchReset) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma alloc_simple : simple (body exactPoolAlloc0) = true.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram abiFuelM W U X64Words.eqb add set64.
Lemma rows k name fd values s vs t :
  lookup P name = Some fd -> simple (body fd) = true ->
  invoke P (exec P k) name values s = Ok (vs,t) -> Stable (heap s) (heap t).
Proof.
  intros Code Safe Run. unfold invoke in Run. rewrite Code in Run.
  destruct (bind_ok Run) as [[r u] [Body Last]]. injection Last as _ Eq. subst t.
  destruct k as [|k];[discriminate Body|].
  rewrite exec_unroll in Body. exact (standard k (body fd) _ r u Safe Body).
Qed.
Lemma plain k c s r t :
  ordinary c = true -> exec P (Datatypes.S k) c s = Ok (r,t) ->
  Advance (heap s) (heap t).
Proof.
  unfold ordinary. intros Safe Run.
  apply andb_true_iff in Safe as [Top Arr].
  apply AguaLPendingTempListAfterFrontier.fixed.
  - exact (exec_control_preserved (W 0) (fun _ => false) P (Datatypes.S k)
      ltac:(intros fn fd Bad;discriminate) c s r t Top Run).
  - unfold poolSavedTop,readWord.
    rewrite (exec_array_preserved 62 (fun _ => false) P (Datatypes.S k)
      ltac:(intros fn fd Bad;discriminate) c s r t Arr Run (tier0 62) eq_refl).
    reflexivity.
Qed.
Section Actual.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Local Notation limits := (AguaLPendingTempListAfterTier.limits input pins).
Lemma commit owner k a i e s r t :
  safe owner (St64 a i e) = true ->
  At owner (Datatypes.S k) (St64 a i e) s ->
  exec P (Datatypes.S k) (St64 a i e) s = Ok (r,t) ->
  isolated owner = false -> Advance (heap s) (heap t).
Proof.
  intros Safe Path Run Main.
  cbn [safe] in Safe. apply orb_true_iff in Safe as [Simple|Change].
  { exact (plain _ _ _ _ _ Simple Run). }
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
  exact (push _ _ _ Old (limits owner k b d s x y Allowed Path Base Size Old)
    (AguaLPendingTempListAfterFrontierBase.low input pins _ _ _ _ _ _ Allowed Path Base) Inside).
Qed.
Lemma specialized final k owner outputs f args s values replies t :
  isolated owner = false -> isolated f = true ->
  At owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) ->
  Valid final (heap s) -> Valid final (heap t).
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
  - refine (preserve _ _ _ (rows _ _ _ _ _ _ _ AguaLPendingLqReset.reset_code reset_simple Run) _ Good).
    exact (AguaLPendingTempListAfterFrontierReset.reset _ _ _ _ _ Old
      (AguaLPendingTempListAfterFrontierReset.reached input pins _ _ _ _ _ Path) Run).
  - assert (Code : lookup P "pool_alloc0" = Some exactPoolAlloc0).
    { rewrite pool_alloc0_literal. exact AguaLPendingSliceBypass.allocCode. }
    destruct (pool_alloc0_success _ _ _ _ _ _ _ Code Run) as [_ Facts].
    exact (preserve _ _ _ (rows _ _ _ _ _ _ _ Code alloc_simple Run)
      (proj2 (allocated _ _ _ _ (proj1 Old) Facts)) Good).
Qed.
End Actual.
End AguaLPendingTempListAfterFrontierMove.
Print Assumptions AguaLPendingTempListAfterFrontierMove.plain
  AguaLPendingTempListAfterFrontierMove.commit AguaLPendingTempListAfterFrontierMove.specialized.
