(** The exact-fill path. TEST R14 and JS reject capacities with bit 63
    set before the modulo doubling result in R12 can reach realloc. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CallHoare X64SetupStoreBytes
  X64ExecutionBound X64PrintGuard X64ELFMapping X64OutputExecution X64OutputSteps
  X64OutputFrame X64OutputCalls X64OutputDispatch X64OutputPaths X64MainDec32
  X64MainMapDecode X64MainCloseDecode X64MainReadNop AguaLCompilerCmp.
Import ListNotations X64Words X64 X64Memory X64CallHoare X64SetupStoreBytes
  X64ExecutionBound X64PrintGuard X64ELFMapping X64OutputExecution X64OutputSteps
  X64OutputFrame X64OutputCalls X64OutputDispatch X64OutputPaths X64MainDec32
  X64MainMapDecode X64MainCloseDecode X64MainReadNop.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainGrowCode.

Definition testFull := [B 77; B 133; B 246].
Definition overflowDisp := [B 244; B 3; B 0; B 0].
Definition passOld := [B 76; B 137; B 255].
Definition passDouble := [B 76; B 137; B 230].
Definition reallocDisp := [B 177; B 80; B 17; B 0].
Definition replacePtr := [B 73; B 137; B 199].
Definition replaceCap := [B 77; B 137; B 229].
Definition testNew := [B 72; B 133; B 192].
Definition useNew := [B 117; B 182].
Definition toFailure := [B 233; B 194; B 3; B 0; B 0].
Definition growText := testFull ++ (B 15 :: B 136 :: overflowDisp) ++ passOld ++
  passDouble ++ (B 232 :: reallocDisp) ++ replacePtr ++ replaceCap ++ testNew ++ useNew ++ toFailure.
Definition GrowAt m b := BytesAt m (site b 1498635) growText.

Lemma grow_loaded f b m :
  ImageAt f b m -> FileAt f 1494539 growText -> GrowAt m b.
Proof.
  intros Image Code. refine (to_bytes f b m 1498635 1494539 growText Image Code _).
  intros i Bound. change (i < 36)%nat in Bound. unfold Offsets. lia.
Qed.

Definition growArgs d := setReg (setReg d RDI (regs d R15)) RSI (regs d R12).
Definition growCall b d := callState (growArgs d) (site b 1498655).
Definition enlarged d := setReg (setReg d R15 (regs d RAX)) R13 (regs d R12).

Local Opaque W U load store mapExecute closeExecute readExecute.

Lemma sign_bit v : msb v = negb (U v <? halfModulus).
Proof.
  rewrite AguaLCompilerCmp.msb_signed. unfold X64Words.S.
  pose proof (U_range v).
  destruct (U v <? halfModulus); cbn [negb].
  - apply Z.ltb_ge. lia.
  - apply Z.ltb_lt. lia.
Qed.

Lemma doubled_exact cap : U cap < halfModulus -> U (add cap cap) = U cap + U cap.
Proof.
  intro Small. pose proof (U_range cap). rewrite add_unsigned.
  apply Z.mod_small. unfold halfModulus, wordModulus in *. lia.
Qed.

Lemma check_run b d bits :
  GrowAt (dmem d) b ->
  drive readExecute 2 (State d (site b 1498635)) bits =
    Some (State (tested d R14 bits)
      (site b (if negb (U (regs d R14) <? halfModulus) then 1499656 else 1498644)),skip bits).
Proof.
  intro Code.
  pose proof (scalar_step b 1498635 1498638 d bits testFull (ScalarExtra (TestSelf R14)) 3
    (tested d R14 bits) (skip bits) ltac:(cbn [testFull List.length]; lia) eq_refl
    ltac:(intro; unfold Fresh; repeat split; reflexivity) ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498635 growText 0 testFull eq_refl Code)) as Test.
  pose proof (near_step b 1498638 1498644 1499656 1012 (tested d R14 bits) (skip bits)
    (B 136) overflowDisp CS eq_refl eq_refl eq_refl eq_refl eq_refl
    (subbytes _ b 1498635 growText 3 (B 15 :: B 136 :: overflowDisp) eq_refl Code)) as Branch.
  change (test CS (status (tested d R14 bits))) with (msb (regs d R14)) in Branch.
  rewrite sign_bit in Branch.
  apply lift_close, lift_map.
  refine (chain _ _ _ _ _ _ _ 1 _ _ Test _).
  exact (chain _ _ _ _ _ _ _ 0 _ _ (ordinary _ _ _ _ _ _ _ Branch) eq_refl).
Qed.

Lemma send_run b d bits :
  GrowAt (dmem d) b -> Ready d ->
  drive readExecute 3 (State d (site b 1498644)) bits =
    Some (State (growCall b d) (site b 2633424),bits).
Proof.
  intros Code Space.
  pose proof (move64 b 1498644 1498647 d bits passOld RDI R15 eq_refl
    ltac:(intro; reflexivity) (subbytes _ b 1498635 growText 9 passOld eq_refl Code)
    ltac:(cbn [passOld List.length]; lia)) as Ptr.
  pose proof (move64 b 1498647 1498650 (setReg d RDI (regs d R15)) bits passDouble RSI R12 eq_refl
    ltac:(intro; reflexivity) (subbytes _ b 1498635 growText 12 passDouble eq_refl Code)
    ltac:(cbn [passDouble List.length]; lia)) as Len.
  pose proof (direct_call b 1498650 1498655 2633424 1134769 (growArgs d) bits reallocDisp
    eq_refl eq_refl eq_refl eq_refl Space
    (subbytes _ b 1498635 growText 15 (B 232 :: reallocDisp) eq_refl Code)) as Call.
  apply lift_close, lift_map, lift_argv, lift_scalar.
  refine (link _ _ _ _ _ _ _ 2 _ _ Ptr _).
  refine (link _ _ _ _ _ _ _ 1 _ _ Len _).
  exact (link _ _ _ _ _ _ _ 0 _ _ Call eq_refl).
Qed.

End X64MainGrowCode.
Print Assumptions X64MainGrowCode.check_run X64MainGrowCode.send_run
  X64MainGrowCode.doubled_exact.
