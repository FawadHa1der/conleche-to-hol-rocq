(** Pinned checker.s lines 111708--111714. VA [0x206e55,0x206e7e),
    file offset 0x205e55. SHA-256 of the 41 bytes
    6883649a2515613d40f41f2c7c5b9dd145eabeff55faf6b421b7baf81c194c4b. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CheckAPinBytes X64CheckerCallBytes
  X64RomBlockOps X64LinkedBlocks X64CheckerGroup022 X64ReservedRows X64RomLsBytes.
Import ListNotations X64Words X64 X64Memory X64CheckAPinBytes X64CheckerCallBytes
  X64RomBlockOps X64LinkedBlocks X64ReservedRows X64RomLsBytes.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomZeroBytes.

Definition zeroOctets : list Z :=
  [72;137;68;36;8;
   72;184;0;0;0;0;1;0;0;0;
   72;59;68;36;8;
   15;134;108;122;250;255;
   73;131;238;1;
   15;130;89;122;250;255;
   232;202;3;0;0].
Definition afterZero b := nextPC (afterLs b) false.
Definition internZeroPC b := W (b + 2126408).

Lemma after_zero_address b : afterZero b = W (b + 2125438).
Proof.
  unfold afterZero, nextPC. rewrite after_ls_address.
  unfold offset. rewrite U_W, W_add_mod. cbn [fuelAt]. f_equal. lia.
Qed.

Lemma zero_piece :
  firstn 41 (skipn 920 (blockBytes X64CheckerBytes0223.linkedBlock)) = map B zeroOctets.
Proof.
  change (firstn 41 (skipn 920 (List.concat X64CheckerBytes0223.rows)) = map B zeroOctets).
  vm_compute. reflexivity.
Qed.

Lemma zero_slice b : LinkedSlice b (afterLs b) zeroOctets.
Proof.
  refine (linked_slice b _ _ 920 41 _ zero_piece).
  exact (after_ls_address b).
Qed.

Local Ltac shape := split; [reflexivity|split; [lia|]].
Lemma zero_op_0 b : ReservedRow (afterLs b) zeroOctets 0 5 (W 0) (putLocal 1 RAX).
Proof. shape. reflexivity. Qed.
Lemma zero_op_5 b : ReservedRow (afterLs b) zeroOctets 5 10 (W 0) (Mov64 (Reg RAX) (Imm 4294967296)).
Proof. shape. reflexivity. Qed.
Lemma zero_op_15 b : ReservedRow (afterLs b) zeroOctets 15 5 (W 0) (cmpLocal 1).
Proof. shape. reflexivity. Qed.
Lemma zero_op_20 b : ReservedRow (afterLs b) zeroOctets 20 6 (pinErrorPC b) (JumpIf CBE EmptyString).
Proof.
  shape.
  change ((if X64Words.eqb (add (offset (offset (afterLs b) 20) 6) (W (-361876))) (pinErrorPC b)
    then Some (JumpIf CBE EmptyString,6%nat) else None) = Some (JumpIf CBE EmptyString,6%nat)).
  assert (Hit : add (offset (offset (afterLs b) 20) 6) (W (-361876)) = pinErrorPC b).
  { rewrite after_ls_address, reserved_relative. unfold pinErrorPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
Lemma zero_op_26 b : ReservedRow (afterLs b) zeroOctets 26 4 (W 0) (Bin Sub (Reg R14) (Imm 1)).
Proof. shape. reflexivity. Qed.
Lemma zero_op_30 b : ReservedRow (afterLs b) zeroOctets 30 6 (exhaustedPC b) (JumpIf CB EmptyString).
Proof.
  shape.
  change ((if X64Words.eqb (add (offset (offset (afterLs b) 30) 6) (W (-361895))) (exhaustedPC b)
    then Some (JumpIf CB EmptyString,6%nat) else None) = Some (JumpIf CB EmptyString,6%nat)).
  assert (Hit : add (offset (offset (afterLs b) 30) 6) (W (-361895)) = exhaustedPC b).
  { rewrite after_ls_address, reserved_relative. unfold exhaustedPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
Lemma zero_op_36 b : ReservedRow (afterLs b) zeroOctets 36 5 (internZeroPC b) (Call EmptyString).
Proof.
  shape.
  change ((if X64Words.eqb (add (offset (offset (afterLs b) 36) 5) (W 970)) (internZeroPC b)
    then Some (Call EmptyString,5%nat) else None) = Some (Call EmptyString,5%nat)).
  assert (Hit : add (offset (offset (afterLs b) 36) 5) (W 970) = internZeroPC b).
  { rewrite after_ls_address, reserved_relative. unfold internZeroPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.

Theorem zero_rows b :
  CallRows b (afterLs b) zeroOctets 1 false (internZeroPC b).
Proof.
  constructor.
  - constructor.
    + exact (zero_op_0 b).
    + exact (zero_op_5 b).
    + exact (zero_op_15 b).
    + exact (zero_op_20 b).
  - discriminate.
  - exact (zero_op_26 b).
  - exact (zero_op_30 b).
  - exact (zero_op_36 b).
Qed.

End X64RomZeroBytes.
