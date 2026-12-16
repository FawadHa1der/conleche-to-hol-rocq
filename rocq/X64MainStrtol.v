(** Main after __isoc23_strtol: signed low-word result test, argument
    shift, DEC EBP and the final shared argc compare. No filename is
    dereferenced on the nonpositive or usage edges. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes X64ExecutionBound
  X64MainMoves X64PrintGuard X64ELFMapping X64OutputExecution X64OutputSteps X64OutputFrame
  X64OutputPaths X64MainTest32 X64MainDec32.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes X64ExecutionBound
  X64MainMoves X64PrintGuard X64ELFMapping X64OutputExecution X64OutputSteps X64OutputFrame
  X64OutputPaths X64MainTest32 X64MainDec32.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainStrtol.

Definition saveJobs := [B 72; B 137; B 195].
Definition testJobs := [B 133; B 219].
Definition badJobs := [B 15; B 142; B 225; B 4; B 0; B 0].
Definition advanceArg := [B 73; B 131; B 198; B 8].
Definition decArgc := [B 255; B 205].
Definition finalCount := [B 131; B 253; B 2].
Definition wrongCount := [B 15; B 133; B 203; B 2; B 0; B 0].
Definition loadPath := [B 77; B 139; B 102; B 8].
Definition passPath := [B 76; B 137; B 231].
Definition readOnly := [B 49; B 246].
Definition noVector := [B 49; B 192].
Definition openDisp := [B 86; B 81; B 17; B 0].
Definition pathText := saveJobs ++ testJobs ++ badJobs ++ advanceArg ++ decArgc ++
  finalCount ++ wrongCount ++ loadPath ++ passPath ++ readOnly ++ noVector ++
  (B 232 :: openDisp).
Definition PathAt m b := BytesAt m (site b 1498336) pathText.

Lemma path_size : Z.of_nat (List.length pathText) = 42.
Proof. reflexivity. Qed.

Lemma path_loaded f b m :
  ImageAt f b m -> FileAt f 1494240 pathText -> PathAt m b.
Proof.
  intros Image Code. refine (to_bytes f b m 1498336 1494240 pathText Image Code _).
  intros i Bound. pose proof path_size. unfold Offsets. lia.
Qed.

Definition jobTest d (bits : Bits) :=
  tested32 (setReg d RBX (regs d RAX)) RBX (bits 0%nat).
Definition jobCount d := sign32 (low d RAX).
Definition nextArg d :=
  let x := W 8 in let y := regs d R14 in let v := add x y in
  setReg (setFlags d (addFlags x y v)) R14 v.
Definition shifted d bits := dec32 (nextArg (jobTest d bits)) RBP.
Definition countedArgs d := setFlags d (cmpFlags32 (low d RBP) (lo32 2)).

Local Opaque W U.

Theorem job_branch b d bits :
  PathAt (dmem d) b ->
  drive argvExecute 3 (State d (site b 1498336)) bits =
    Some (State (jobTest d bits)
      (site b (if jobCount d <=? 0 then 1499596 else 1498347)),skip bits).
Proof.
  intro Code.
  set (s := setReg d RBX (regs d RAX)).
  pose proof (move64 b 1498336 1498339 d bits saveJobs RBX RAX eq_refl
    ltac:(intro; reflexivity) (subbytes _ b 1498336 pathText 0 saveJobs eq_refl Code)
    ltac:(cbn [saveJobs List.length]; lia)) as Save.
  pose proof (test32_step b 1498339 1498341 s bits (B 219) RBX eq_refl
    ltac:(intro; reflexivity) (subbytes _ b 1498336 pathText 3 testJobs eq_refl Code)) as Check.
  pose proof (near_step b 1498341 1498347 1499596 1249 (jobTest d bits) (skip bits)
    (B 142) [B 225; B 4; B 0; B 0] CLE eq_refl eq_refl eq_refl eq_refl eq_refl
    (subbytes _ b 1498336 pathText 5 badJobs eq_refl Code)) as Branch.
  assert (Take : test CLE (status (jobTest d bits)) = (jobCount d <=? 0))
    by exact (test_nonpositive s RBX (bits 0%nat)).
  rewrite Take in Branch.
  apply lift_test.
  exact (X64MainMoves.drive_more testExecute 1 2 _ _ _ _ _ _
    (single _ _ _ _ _ _ _ Save)
    (X64MainMoves.drive_more testExecute 1 1 _ _ _ _ _ _ Check
      (single _ _ _ _ _ _ _ Branch))).
Qed.

Lemma advance_arg b d bits :
  BytesAt (dmem d) (site b 1498347) advanceArg ->
  Step b 1498347 d bits 1498351 (nextArg d) bits.
Proof.
  intro Code.
  refine (regular_step b 1498347 1498351 d bits advanceArg (Bin Add (Reg R14) (Imm 8))
    4 _ _ _ eq_refl _ _ Code).
  - cbn [advanceArg List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp readOp]. rewrite readReg64, writeReg64. reflexivity.
Qed.

Lemma shift_args b d bits :
  PathAt (dmem d) b ->
  drive argvExecute 2 (State d (site b 1498347)) bits =
    Some (State (dec32 (nextArg d) RBP) (site b 1498353),bits).
Proof.
  intro Code.
  pose proof (advance_arg b d bits
    (subbytes _ b 1498336 pathText 11 advanceArg eq_refl Code)) as Advance.
  pose proof (dec_ebp b 1498351 1498353 (nextArg d) bits eq_refl
    (subbytes _ b 1498336 pathText 15 decArgc eq_refl Code)) as Dec.
  exact (X64MainMoves.drive_more argvExecute 1 1 _ _ _ _ _ _
    (lift_test _ _ _ _ (single _ _ _ _ _ _ _ Advance)) Dec).
Qed.

Lemma shifted_count d bits : 1 <= low d RBP ->
  low (shifted d bits) RBP = low d RBP - 1.
Proof.
  intro Bound. exact (proj1 (dec_ebp_result (nextArg (jobTest d bits)) Bound)).
Qed.

Lemma shifted_arg d bits : regs (shifted d bits) R14 = offset (regs d R14) 8.
Proof.
  change (add (W 8) (regs d R14) = offset (regs d R14) 8).
  unfold add, offset. rewrite U_W, Z.add_comm. reflexivity.
Qed.

Lemma count_flag d :
  test CNE (status (countedArgs d)) = negb (low d RBP =? 2).
Proof.
  change (negb (lo32 (low d RBP - 2) =? 0) = negb (low d RBP =? 2)).
  apply (f_equal negb). apply Bool.eq_true_iff_eq. rewrite !Z.eqb_eq.
  pose proof (low_range d RBP). unfold lo32. split.
  - intro Zero. apply Z.mod_divide in Zero; [|lia]. destruct Zero as [k Eq]. lia.
  - intro Equal. rewrite Equal. reflexivity.
Qed.

Theorem count_branch b d bits :
  PathAt (dmem d) b ->
  drive argvExecute 2 (State d (site b 1498353)) bits =
    Some (State (countedArgs d)
      (site b (if negb (low d RBP =? 2) then 1499077 else 1498362)),bits).
Proof.
  intro Code.
  pose proof (extra_step b 1498353 1498356 d bits finalCount (Cmp32 RBP 2) 3
    (countedArgs d) bits ltac:(cbn [finalCount List.length]; lia)
    eq_refl ltac:(intro; reflexivity) ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498336 pathText 17 finalCount eq_refl Code)) as Compare.
  pose proof (near_step b 1498356 1498362 1499077 715 (countedArgs d) bits
    (B 133) [B 203; B 2; B 0; B 0] CNE eq_refl eq_refl eq_refl eq_refl eq_refl
    (subbytes _ b 1498336 pathText 20 wrongCount eq_refl Code)) as Branch.
  rewrite count_flag in Branch. apply lift_scalar.
  refine (link _ _ _ _ _ _ _ 1 _ _ Compare _).
  exact (link _ _ _ _ _ _ _ 0 _ _ Branch eq_refl).
Qed.

End X64MainStrtol.
Print Assumptions X64MainStrtol.job_branch X64MainStrtol.shift_args X64MainStrtol.count_branch.
