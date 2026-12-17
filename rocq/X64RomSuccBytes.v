(** Pinned checker.s lines 111715--111722. VA [0x206e7e,0x206eac),
    file offset 0x205e7e. SHA-256 of the 46 bytes
    7b46839c30924c71140301f9f252ee4d2533dc81527d4875dd92e316984b6c12. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CheckAPinBytes X64CheckerCallBytes
  X64RomBlockOps X64LinkedBlocks X64CheckerGroup022 X64ReservedRows X64RomZeroBytes.
Import ListNotations X64Words X64 X64Memory X64CheckAPinBytes X64CheckerCallBytes
  X64RomBlockOps X64LinkedBlocks X64ReservedRows X64RomZeroBytes.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomSuccBytes.

Definition succOctets : list Z :=
  [72;137;68;36;16;
   72;184;0;0;0;0;1;0;0;0;
   72;59;68;36;16;
   15;134;67;122;250;255;
   72;139;124;36;16;
   73;131;238;1;
   15;130;43;122;250;255;
   232;62;2;0;0].
Definition afterSucc b := nextPC (afterZero b) true.
Definition internSuccPC b := W (b + 2126058).

Lemma after_succ_address b : afterSucc b = W (b + 2125484).
Proof.
  unfold afterSucc, nextPC. rewrite after_zero_address.
  unfold offset. rewrite U_W, W_add_mod. cbn [fuelAt]. f_equal. lia.
Qed.

Lemma succ_piece :
  firstn 46 (skipn 961 (blockBytes X64CheckerBytes0223.linkedBlock)) = map B succOctets.
Proof.
  change (firstn 46 (skipn 961 (List.concat X64CheckerBytes0223.rows)) = map B succOctets).
  vm_compute. reflexivity.
Qed.

Lemma succ_slice b : LinkedSlice b (afterZero b) succOctets.
Proof.
  refine (linked_slice b _ _ 961 46 _ succ_piece).
  exact (after_zero_address b).
Qed.

Local Ltac shape := split; [reflexivity|split; [lia|]].
Lemma succ_op_0 b : ReservedRow (afterZero b) succOctets 0 5 (W 0) (putLocal 2 RAX).
Proof. shape. reflexivity. Qed.
Lemma succ_op_5 b : ReservedRow (afterZero b) succOctets 5 10 (W 0) (Mov64 (Reg RAX) (Imm 4294967296)).
Proof. shape. reflexivity. Qed.
Lemma succ_op_15 b : ReservedRow (afterZero b) succOctets 15 5 (W 0) (cmpLocal 2).
Proof. shape. reflexivity. Qed.
Lemma succ_op_20 b : ReservedRow (afterZero b) succOctets 20 6 (pinErrorPC b) (JumpIf CBE EmptyString).
Proof.
  shape.
  change ((if X64Words.eqb (add (offset (offset (afterZero b) 20) 6) (W (-361917))) (pinErrorPC b)
    then Some (JumpIf CBE EmptyString,6%nat) else None) = Some (JumpIf CBE EmptyString,6%nat)).
  assert (Hit : add (offset (offset (afterZero b) 20) 6) (W (-361917)) = pinErrorPC b).
  { rewrite after_zero_address, reserved_relative. unfold pinErrorPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
Lemma succ_op_26 b : ReservedRow (afterZero b) succOctets 26 5 (W 0) (getLocal RDI 2).
Proof. shape. reflexivity. Qed.
Lemma succ_op_31 b : ReservedRow (afterZero b) succOctets 31 4 (W 0) (Bin Sub (Reg R14) (Imm 1)).
Proof. shape. reflexivity. Qed.
Lemma succ_op_35 b : ReservedRow (afterZero b) succOctets 35 6 (exhaustedPC b) (JumpIf CB EmptyString).
Proof.
  shape.
  change ((if X64Words.eqb (add (offset (offset (afterZero b) 35) 6) (W (-361941))) (exhaustedPC b)
    then Some (JumpIf CB EmptyString,6%nat) else None) = Some (JumpIf CB EmptyString,6%nat)).
  assert (Hit : add (offset (offset (afterZero b) 35) 6) (W (-361941)) = exhaustedPC b).
  { rewrite after_zero_address, reserved_relative. unfold exhaustedPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
Lemma succ_op_41 b : ReservedRow (afterZero b) succOctets 41 5 (internSuccPC b) (Call EmptyString).
Proof.
  shape.
  change ((if X64Words.eqb (add (offset (offset (afterZero b) 41) 5) (W 574)) (internSuccPC b)
    then Some (Call EmptyString,5%nat) else None) = Some (Call EmptyString,5%nat)).
  assert (Hit : add (offset (offset (afterZero b) 41) 5) (W 574) = internSuccPC b).
  { rewrite after_zero_address, reserved_relative. unfold internSuccPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.

Theorem succ_rows b :
  CallRows b (afterZero b) succOctets 2 true (internSuccPC b).
Proof.
  constructor.
  - constructor.
    + exact (succ_op_0 b).
    + exact (succ_op_5 b).
    + exact (succ_op_15 b).
    + exact (succ_op_20 b).
  - intro Used. exact (succ_op_26 b).
  - exact (succ_op_31 b).
  - exact (succ_op_35 b).
  - exact (succ_op_41 b).
Qed.

End X64RomSuccBytes.
