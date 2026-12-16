(** Decode the tag and reason index before either table selection. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Proofs X64CallHoare
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound X64DecodeRM
  X64DecodeChecker X64MainMoves X64PrintGuard X64OutputExecution X64OutputSteps X64OutputBytes
  X64OutputCalls X64OutputDispatch X64OutputPaths
  X64MemoryOwnership X64OutputFrame AguaLGenLea.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Proofs X64CallHoare
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound X64DecodeRM
  X64DecodeChecker X64MainMoves X64PrintGuard X64OutputExecution X64OutputSteps X64OutputBytes
  X64OutputCalls X64OutputDispatch X64OutputPaths
  X64MemoryOwnership X64OutputFrame AguaLGenLea.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64OutputReason.

Definition tag x := U x mod 4.
Definition why x := U x / 4.
Definition copy32 d := setReg d RAX (W (lo32 (U (regs d RDI)))).
Definition masked d (bits : Bits) :=
  narrowResult d RAX (Z.land (lo32 (U (regs d RAX))) (lo32 3)) (bits 0%nat).
Definition shifted d (bits : Bits) :=
  let x := U (regs d RCX) in
  let v := W (Z.shiftr x 2) in
  setReg (setFlags d (fromResult v (Z.testbit x 1) (bits 0%nat) (bits 1%nat))) RCX v.

Lemma copy_step b d bits : Loaded (dmem d) b ->
  Step b 1499896 d bits 1499898 (copy32 d) bits.
Proof.
  intro Code. refine (regular_step b 1499896 1499898 d bits copyCode (Mov32 (Reg RAX) (Reg RDI))
    2 _ _ _ eq_refl _ _ (at_copyCode _ _ Code)).
  - cbn [copyCode List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp readRM]. rewrite writeReg32_zero_extends.
    change (Some (State (setReg d RAX (W (lo32 (U (W (lo32 (U (regs d RDI))))))))
      (site b 1499898),bits) = Some (State (copy32 d) (site b 1499898),bits)).
    unfold lo32. rewrite U_W.
    rewrite (Z.mod_small (_ mod 4294967296) wordModulus).
    + rewrite Z.mod_mod by lia. reflexivity.
    + pose proof (Z.mod_pos_bound (U (regs d RDI)) 4294967296 ltac:(lia)).
      unfold wordModulus. lia.
Qed.

Lemma mask_step b d bits : Loaded (dmem d) b ->
  Step b 1499898 d bits 1499901 (masked d bits) (skip bits).
Proof.
  intro Code. refine (extra_step b 1499898 1499901 d bits maskCode (And32 RAX 3)
    3 _ _ _ eq_refl _ _ _ (at_maskCode _ _ Code)).
  - cbn [maskCode List.length]. lia.
  - intro. reflexivity.
  - intro. reflexivity.
  - reflexivity.
Qed.

Lemma shift_step b d bits : Loaded (dmem d) b ->
  Step b 1499904 d bits 1499908 (shifted d bits) (skip (skip bits)).
Proof.
  intro Code. refine (regular_step b 1499904 1499908 d bits shiftReason (Shift Shr (Reg RCX) (CImm 2))
    4 _ _ _ eq_refl _ _ (at_shiftReason _ _ Code)).
  - cbn [shiftReason List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp]. rewrite readReg64.
    cbn [shiftCount]. change (2 mod 64) with 2.
    cbn [choose Z.eqb Pos.eqb]. rewrite writeReg64. reflexivity.
Qed.

Lemma mask_value d bits : regs (masked (copy32 d) bits) RAX = W (tag (regs d RDI)).
Proof.
  change (W (Z.land (lo32 (U (W (lo32 (U (regs d RDI)))))) (Z.ones 2)) =
          W (U (regs d RDI) mod 4)).
  unfold lo32. rewrite U_W, Z.land_ones by lia.
  rewrite (Z.mod_small (_ mod 4294967296) wordModulus).
  - rewrite Z.mod_mod by lia.
    change (2^2) with 4. rewrite Z.mod_mod_divide by (exists 1073741824; reflexivity). reflexivity.
  - pose proof (Z.mod_pos_bound (U (regs d RDI)) 4294967296 ltac:(lia)).
    unfold wordModulus. lia.
Qed.

Lemma shift_value d bits : U (regs (shifted d bits) RCX) = why (regs d RCX).
Proof.
  change (U (W (Z.shiftr (U (regs d RCX)) 2)) = why (regs d RCX)).
  rewrite Z.shiftr_div_pow2 by lia. unfold why. rewrite U_W, Z.mod_small; [reflexivity|].
  change (0 <= U (regs d RCX) / 4 < wordModulus).
  pose proof (U_range (regs d RCX)). unfold wordModulus in *. lia.
Qed.

Definition indexed d bits :=
  let x := masked (copy32 d) bits in
  compared (shifted (setReg x RCX (regs x RDI)) (skip bits)) RDI 639.

Lemma above x :
  test CA (subFlags x (W 639) (sub x (W 639))) = (639 <? U x).
Proof.
  cbn [test]. rewrite sub_carry_unsigned, sub_zero_equal.
  change (negb (U x <? 639) && negb (U x =? 639) = (639 <? U x)).
  apply Bool.eq_true_iff_eq.
  rewrite Bool.andb_true_iff, !Bool.negb_true_iff, Z.ltb_ge, Z.eqb_neq, Z.ltb_lt. lia.
Qed.

Local Opaque U W sub add numericExecute outputExecute choose.
Theorem index_run b d bits :
  Loaded (dmem d) b ->
  drive outputExecute 6 (State d (site b 1499896)) bits =
    Some (State (indexed d bits)
      (site b (if 639 <? U (regs d RDI) then 1499933 else 1499917)),skip (skip (skip bits))) /\
  regs (indexed d bits) RAX = W (tag (regs d RDI)) /\
  U (regs (indexed d bits) RCX) = why (regs d RDI).
Proof.
  intro Code.
  set (x := masked (copy32 d) bits).
  set (y := setReg x RCX (regs x RDI)).
  set (z := shifted y (skip bits)).
  pose proof (copy_step b d bits Code) as Copy.
  pose proof (mask_step b (copy32 d) bits Code) as Mask.
  pose proof (move64 b 1499901 1499904 x (skip bits) copyReason RCX RDI eq_refl
    ltac:(intro; reflexivity) (at_copyReason _ _ Code) ltac:(cbn [copyReason List.length]; lia)) as Move.
  pose proof (shift_step b y (skip bits) Code) as Shifted.
  pose proof (run_compareReason b z (skip (skip (skip bits))) Code) as Cmp.
  pose proof (run_branchUnknown b (indexed d bits) (skip (skip (skip bits))) Code) as Branch.
  assert (Take : test CA (status (indexed d bits)) = (639 <? U (regs d RDI)))
    by exact (above (regs d RDI)).
  unfold Step in Copy, Mask, Move, Shifted, Cmp, Branch. rewrite Take in Branch.
  change (choose (outputExecute (State z (site b 1499908))) (skip (skip (skip bits))) =
    Some (State (indexed d bits) (site b 1499915),skip (skip (skip bits)))) in Cmp.
  split.
  - cbn [drive]. rewrite Copy, Mask. fold x. rewrite Move. fold y. rewrite Shifted.
    fold z. rewrite Cmp, Branch. reflexivity.
  - split; [exact (mask_value d bits)|exact (shift_value y (skip bits))].
Qed.

End X64OutputReason.
Print Assumptions X64OutputReason.index_run.
