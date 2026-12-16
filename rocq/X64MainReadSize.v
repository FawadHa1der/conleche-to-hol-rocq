(** The machine reads the second st_size even when fstat returns an error.
    CMOVLE defaults the capacity on nonpositive lengths. CMOVNE defaults
    it on a nonzero low dword result. No signed overflow in C is required. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes
  X64ExecutionBound X64MainMoves X64PrintGuard X64ELFMapping X64OutputSteps
  X64OutputExecution X64OutputFrame X64OutputDispatch X64CallerSelect
  X64MainTest32 X64MainDec32 X64MainMapDecode X64MainMapFlags X64MainCloseDecode.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes X64ExecutionBound
  X64MainMoves X64PrintGuard X64ELFMapping X64OutputSteps X64OutputExecution
  X64OutputFrame X64OutputDispatch X64CallerSelect X64MainTest32 X64MainDec32
  X64MainMapDecode X64MainMapFlags X64MainCloseDecode.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainReadSize.

Definition statSize := [B 72; B 139; B 140; B 36; B 232; B 0; B 0; B 0].
Definition plusOne := [B 76; B 141; B 105; B 1].
Definition sizeTest := [B 72; B 133; B 201].
Definition sizeDefault := [B 185; B 0; B 0; B 1; B 0].
Definition ifSmall := [B 76; B 15; B 78; B 233].
Definition statusTest := [B 133; B 192].
Definition ifError := [B 76; B 15; B 69; B 233].
Definition passSize := [B 76; B 137; B 239].
Definition mallocDisp := [B 230; B 80; B 17; B 0].
Definition sizeText := statSize ++ plusOne ++ sizeTest ++ sizeDefault ++ ifSmall ++
  statusTest ++ ifError ++ passSize ++ (B 232 :: mallocDisp).
Definition SizeAt m b := BytesAt m (site b 1498516) sizeText.

Lemma size_loaded f b m :
  ImageAt f b m -> FileAt f 1494420 sizeText -> SizeAt m b.
Proof.
  intros Image Code. refine (to_bytes f b m 1498516 1494420 sizeText Image Code _).
  intros i Bound. change (i < 38)%nat in Bound. unfold Offsets. lia.
Qed.

Definition wanted rc size :=
  if rc =? 0 then
    if 0 <? X64Words.S size then W (U size + 1) else W 65536
  else W 65536.

Definition candidate d := setReg d R13 (W (U (regs d RCX) + 1)).
Definition selectDefault d c :=
  setReg d R13 (if test c (status d) then regs d RCX else regs d R13).
Definition seeded d size bits :=
  setReg (tested (candidate (setReg d RCX size)) RCX bits) RCX (W 65536).
Definition sizeChoice d size bits := selectDefault (seeded d size bits) CLE.
Definition errorChoice d (bits : Bits) :=
  selectDefault (tested32 d RAX (bits 0%nat)) CNE.
Definition chosen d size bits := errorChoice (sizeChoice d size bits) (skip bits).

Local Opaque W U load store closeExecute mapExecute.

Lemma capacity_range rc size : 1 <= U (wanted rc size) <= halfModulus.
Proof.
  assert (D : 1 <= U (W 65536) <= halfModulus).
  { rewrite U_W. change (1 <= 65536 <= 9223372036854775808). lia. }
  unfold wanted. destruct (rc =? 0); [|exact D].
  destruct (0 <? X64Words.S size) eqn:Positive; [|exact D].
  apply Z.ltb_lt in Positive. pose proof (U_range size) as Range.
  unfold X64Words.S in Positive.
  destruct (U size <? halfModulus) eqn:Small.
  - apply Z.ltb_lt in Small. rewrite U_W, Z.mod_small;
      unfold halfModulus, wordModulus in *; lia.
  - lia.
Qed.

Lemma le_test v af : test CLE (fromResult v false af false) = negb (0 <? X64Words.S v).
Proof.
  rewrite <- (positive_test v af).
  cbn [test fromResult zf sf ofl]. destruct (msb v), (U v =? 0); reflexivity.
Qed.

Lemma chosen_capacity d size bits :
  regs (chosen d size bits) R13 = wanted (low d RAX) size.
Proof.
  change ((if negb (low d RAX =? 0) then W 65536 else
             if test CLE (fromResult size false (bits 0%nat) false)
             then W 65536 else W (U size + 1)) = wanted (low d RAX) size).
  rewrite le_test. unfold wanted.
  destruct (low d RAX =? 0), (0 <? X64Words.S size); reflexivity.
Qed.

Lemma plus_step b d bits :
  BytesAt (dmem d) (site b 1498524) plusOne ->
  Step b 1498524 d bits 1498528 (candidate d) bits.
Proof.
  intro Code. refine (regular_step b 1498524 1498528 d bits plusOne
    (Lea R13 (Addr RCX None 1)) 4 _ _ _ eq_refl _ _ Code).
  - cbn [plusOne List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp]. unfold addr. cbn [base displacement index].
    rewrite Z.add_0_r. reflexivity.
Qed.

Lemma size_step b d bits :
  BytesAt (dmem d) (site b 1498536) ifSmall ->
  Step b 1498536 d bits 1498540 (selectDefault d CLE) bits.
Proof.
  intro Code. refine (regular_step b 1498536 1498540 d bits ifSmall
    (Cmov CLE R13 (Reg RCX)) 4 _ _ _ eq_refl _ _ Code).
  - cbn [ifSmall List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp]. rewrite readReg64. reflexivity.
Qed.

Lemma status_step b d bits :
  BytesAt (dmem d) (site b 1498542) ifError ->
  Step b 1498542 d bits 1498546 (selectDefault d CNE) bits.
Proof.
  intro Code. refine (regular_step b 1498542 1498546 d bits ifError
    (Cmov CNE R13 (Reg RCX)) 4 _ _ _ eq_refl _ _ Code).
  - cbn [ifError List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp]. rewrite readReg64. reflexivity.
Qed.

Lemma first_run b d bits size :
  SizeAt (dmem d) b -> Slot d 232 size ->
  drive closeExecute 5 (State d (site b 1498516)) bits =
    Some (State (sizeChoice d size bits) (site b 1498540),skip bits).
Proof.
  intros Code Field.
  set (a := setReg d RCX size). set (s := candidate a).
  set (t := tested s RCX bits).
  pose proof (load_slot b 1498516 1498524 d bits statSize 8 RCX 232 size
    ltac:(cbn [statSize List.length]; lia) eq_refl ltac:(intro; reflexivity)
    Field (subbytes _ b 1498516 sizeText 0 statSize eq_refl Code)) as Read.
  pose proof (plus_step b a bits
    (subbytes _ b 1498516 sizeText 8 plusOne eq_refl Code)) as Plus.
  pose proof (extra_step b 1498528 1498531 s bits sizeTest (TestSelf RCX) 3 t (skip bits)
    ltac:(cbn [sizeTest List.length]; lia) eq_refl ltac:(intro; reflexivity)
    ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498516 sizeText 12 sizeTest eq_refl Code)) as Test.
  pose proof (extra_step b 1498531 1498536 t (skip bits) sizeDefault (Imm32 RCX 65536) 5
    (seeded d size bits) (skip bits) ltac:(cbn [sizeDefault List.length]; lia)
    eq_refl ltac:(intro; reflexivity) ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498516 sizeText 15 sizeDefault eq_refl Code)) as Default.
  pose proof (size_step b (seeded d size bits) (skip bits)
    (subbytes _ b 1498516 sizeText 20 ifSmall eq_refl Code)) as Choice.
  apply lift_map, lift_argv, lift_scalar.
  refine (link _ _ _ _ _ _ _ 4 _ _ Read _).
  refine (link _ _ _ _ _ _ _ 3 _ _ Plus _).
  refine (link _ _ _ _ _ _ _ 2 _ _ Test _).
  refine (link _ _ _ _ _ _ _ 1 _ _ Default _).
  exact (link _ _ _ _ _ _ _ 0 _ _ Choice eq_refl).
Qed.

Lemma error_run b d bits :
  SizeAt (dmem d) b ->
  drive closeExecute 2 (State d (site b 1498540)) bits =
    Some (State (errorChoice d bits) (site b 1498546),skip bits).
Proof.
  intro Code.
  pose proof (test32_step b 1498540 1498542 d bits (B 192) RAX eq_refl
    ltac:(intro; reflexivity) (subbytes _ b 1498516 sizeText 24 statusTest eq_refl Code)) as Test.
  pose proof (status_step b (tested32 d RAX (bits 0%nat)) (skip bits)
    (subbytes _ b 1498516 sizeText 26 ifError eq_refl Code)) as Choice.
  apply lift_map, lift_argv, lift_test.
  exact (X64MainMoves.drive_more testExecute 1 1 _ _ _ _ _ _ Test
    (single _ _ _ _ _ _ _ Choice)).
Qed.

Theorem choose_capacity b d bits size :
  SizeAt (dmem d) b -> Slot d 232 size ->
  drive closeExecute 7 (State d (site b 1498516)) bits =
    Some (State (chosen d size bits) (site b 1498546),skip (skip bits)).
Proof.
  intros Code Field.
  exact (X64MainMoves.drive_more closeExecute 5 2 _ _ _ _ _ _
    (first_run b d bits size Code Field)
    (error_run b (sizeChoice d size bits) (skip bits) Code)).
Qed.

End X64MainReadSize.
Print Assumptions X64MainReadSize.capacity_range X64MainReadSize.chosen_capacity
  X64MainReadSize.choose_capacity.
