(** checker.s lines 49999--50004. The cut between linked blocks 99
    and 100 occurs exactly after the array-length comparison, before
    the conditional branch. Each half uses a fresh linked slice. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64CheckAPinBytes X64CheckerCallBytes X64CheckModeBytes X64InternCallBytes
  X64RomBlockOps X64CodeOverlay X64TextImage X64LinkedBlocks X64CheckerLink
  X64InternalImage X64ReservedRows AguaLCheckerImage AguaLCompilerLeaf
  X64FrontCallBytes X64FrontDecisionBytes X64CheckerGroup009 X64CheckerGroup010.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64CheckAPinBytes X64CheckerCallBytes X64CheckModeBytes X64InternCallBytes
  X64RomBlockOps X64CodeOverlay X64TextImage X64LinkedBlocks
  X64InternalImage X64ReservedRows AguaLCheckerImage AguaLCompilerLeaf
  X64FrontCallBytes X64FrontDecisionBytes.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64InstallCountBytes.

Definition countJumpPC b := W (b + 1844761).
Definition installArgsPC b := W (b + 1844782).
Definition compareOctets : list Z :=
  [72;137;68;36;16; 73;131;191;120;9;0;0;0].
Definition countOctets : list Z :=
  [15;134;188;194;254;255; 73;139;135;192;3;0;0; 72;139;0; 72;137;68;36;24].

Lemma count_jump b : offset (afterAllPins b) 13 = countJumpPC b.
Proof.
  rewrite after_all_pins_address. unfold offset, countJumpPC.
  rewrite U_W, W_add_mod. f_equal. lia.
Qed.
Lemma install_args b : offset (countJumpPC b) 21 = installArgsPC b.
Proof.
  unfold offset, countJumpPC, installArgsPC.
  rewrite U_W, W_add_mod. f_equal. lia.
Qed.

Lemma compare_piece :
  firstn 13 (skipn 2148 (blockBytes X64CheckerBytes0099.linkedBlock)) = map B compareOctets.
Proof.
  change (firstn 13 (skipn 2148 (List.concat X64CheckerBytes0099.rows)) = map B compareOctets).
  vm_compute. reflexivity.
Qed.
Lemma count_piece :
  firstn 21 (skipn 0 (blockBytes X64CheckerBytes0100.linkedBlock)) = map B countOctets.
Proof.
  change (firstn 21 (skipn 0 (List.concat X64CheckerBytes0100.rows)) = map B countOctets).
  vm_compute. reflexivity.
Qed.

Local Opaque checkerText.
Lemma compare_slice b : LinkedSlice b (afterAllPins b) compareOctets.
Proof.
  intros m Low High Present.
  pose proof (text_retained (1500476+b) checkerText m ltac:(lia)
    ltac:(rewrite checker_extent; lia) Present) as Text.
  pose proof (subpiece_loaded _ _ _ 2148 13 (check_a_chunk b m Text)) as Part.
  assert (Start : offset (W (1842600+b)) 2148 = afterAllPins b).
  { rewrite after_all_pins_address. unfold offset. rewrite U_W, W_add_mod. f_equal. lia. }
  rewrite Start, compare_piece in Part. exact Part.
Qed.

Lemma chunk100_slice b p xs off len :
  p = W (b + (1844761 + Z.of_nat off)) ->
  firstn len (skipn off (blockBytes X64CheckerBytes0100.linkedBlock)) = map B xs ->
  LinkedSlice b p xs.
Proof.
  intros Addr Piece m Low High Present.
  pose proof (text_retained (1500476+b) checkerText m ltac:(lia)
    ltac:(rewrite checker_extent; lia) Present) as Text.
  pose proof (subpiece_loaded _ _ _ off len (check_return_chunk b m Text)) as Part.
  assert (Start : offset (W (1844761+b)) off = p).
  { rewrite Addr. unfold offset. rewrite U_W, W_add_mod. f_equal. lia. }
  rewrite Start, Piece in Part. exact Part.
Qed.

Lemma count_slice b : LinkedSlice b (countJumpPC b) countOctets.
Proof. exact (chunk100_slice b (countJumpPC b) countOctets 0 21 eq_refl count_piece). Qed.

Local Ltac shape := split; [reflexivity|split; [lia|]].
Lemma compare_op_0 b : ReservedRow (afterAllPins b) compareOctets 0 5 (W 0)
    (putLocal 2 RAX).
Proof. shape. reflexivity. Qed.
Lemma compare_op_5 b : ReservedRow (afterAllPins b) compareOctets 5 8 (W 0)
    (Cmp (Mem (slot R15 2424)) (Imm 0)).
Proof. shape. reflexivity. Qed.
Lemma count_op_0 b : ReservedRow (countJumpPC b) countOctets 0 6 (pinErrorPC b)
    (JumpIf CBE EmptyString).
Proof.
  shape.
  change ((if X64Words.eqb (add (offset (offset (countJumpPC b) 0) 6) (W (-81220))) (pinErrorPC b)
    then Some (JumpIf CBE EmptyString,6%nat) else None) = Some (JumpIf CBE EmptyString,6%nat)).
  assert (Hit : add (offset (offset (countJumpPC b) 0) 6) (W (-81220)) = pinErrorPC b).
  { unfold countJumpPC. rewrite reserved_relative. unfold pinErrorPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
Lemma count_op_6 b : ReservedRow (countJumpPC b) countOctets 6 7 (W 0)
    (Mov64 (Reg RAX) (RM (Mem (slot R15 960)))).
Proof. shape. reflexivity. Qed.
Lemma count_op_13 b : ReservedRow (countJumpPC b) countOctets 13 3 (W 0)
    (Mov64 (Reg RAX) (RM (Mem (slot RAX 0)))).
Proof. shape. reflexivity. Qed.
Lemma count_op_16 b : ReservedRow (countJumpPC b) countOctets 16 5 (W 0)
    (putLocal 3 RAX).
Proof. shape. reflexivity. Qed.

End X64InstallCountBytes.
