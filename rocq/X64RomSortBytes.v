(** Pinned checker.s lines 111723--111730. VA [0x206eac,0x206eda),
    file offset 0x205eac. SHA-256 of the 46 bytes
    e15d4d99afad0fb9ca7beebf4ec77e6fc4161bb68ab5329ba5c3d9c017f89df4. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CheckAPinBytes X64CheckerCallBytes
  X64RomBlockOps X64LinkedBlocks X64CheckerGroup022 X64ReservedRows X64RomSuccBytes.
Import ListNotations X64Words X64 X64Memory X64CheckAPinBytes X64CheckerCallBytes
  X64RomBlockOps X64LinkedBlocks X64ReservedRows X64RomSuccBytes.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomSortBytes.

Definition sortOctets : list Z :=
  [72;137;68;36;24;
   72;184;0;0;0;0;1;0;0;0;
   72;59;68;36;24;
   15;134;21;122;250;255;
   72;139;124;36;24;
   73;131;238;1;
   15;130;253;121;250;255;
   232;118;0;0;0].
Definition afterSort b := nextPC (afterSucc b) true.
Definition internSortPC b := W (b + 2125648).

Lemma after_sort_address b : afterSort b = W (b + 2125530).
Proof.
  unfold afterSort, nextPC. rewrite after_succ_address.
  unfold offset. rewrite U_W, W_add_mod. cbn [fuelAt]. f_equal. lia.
Qed.

Lemma sort_piece :
  firstn 46 (skipn 1007 (blockBytes X64CheckerBytes0223.linkedBlock)) = map B sortOctets.
Proof.
  change (firstn 46 (skipn 1007 (List.concat X64CheckerBytes0223.rows)) = map B sortOctets).
  vm_compute. reflexivity.
Qed.

Lemma sort_slice b : LinkedSlice b (afterSucc b) sortOctets.
Proof.
  refine (linked_slice b _ _ 1007 46 _ sort_piece).
  exact (after_succ_address b).
Qed.

Local Ltac shape := split; [reflexivity|split; [lia|]].
Lemma sort_op_0 b : ReservedRow (afterSucc b) sortOctets 0 5 (W 0) (putLocal 3 RAX).
Proof. shape. reflexivity. Qed.
Lemma sort_op_5 b : ReservedRow (afterSucc b) sortOctets 5 10 (W 0) (Mov64 (Reg RAX) (Imm 4294967296)).
Proof. shape. reflexivity. Qed.
Lemma sort_op_15 b : ReservedRow (afterSucc b) sortOctets 15 5 (W 0) (cmpLocal 3).
Proof. shape. reflexivity. Qed.
Lemma sort_op_20 b : ReservedRow (afterSucc b) sortOctets 20 6 (pinErrorPC b) (JumpIf CBE EmptyString).
Proof.
  shape.
  change ((if X64Words.eqb (add (offset (offset (afterSucc b) 20) 6) (W (-361963))) (pinErrorPC b)
    then Some (JumpIf CBE EmptyString,6%nat) else None) = Some (JumpIf CBE EmptyString,6%nat)).
  assert (Hit : add (offset (offset (afterSucc b) 20) 6) (W (-361963)) = pinErrorPC b).
  { rewrite after_succ_address, reserved_relative. unfold pinErrorPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
Lemma sort_op_26 b : ReservedRow (afterSucc b) sortOctets 26 5 (W 0) (getLocal RDI 3).
Proof. shape. reflexivity. Qed.
Lemma sort_op_31 b : ReservedRow (afterSucc b) sortOctets 31 4 (W 0) (Bin Sub (Reg R14) (Imm 1)).
Proof. shape. reflexivity. Qed.
Lemma sort_op_35 b : ReservedRow (afterSucc b) sortOctets 35 6 (exhaustedPC b) (JumpIf CB EmptyString).
Proof.
  shape.
  change ((if X64Words.eqb (add (offset (offset (afterSucc b) 35) 6) (W (-361987))) (exhaustedPC b)
    then Some (JumpIf CB EmptyString,6%nat) else None) = Some (JumpIf CB EmptyString,6%nat)).
  assert (Hit : add (offset (offset (afterSucc b) 35) 6) (W (-361987)) = exhaustedPC b).
  { rewrite after_succ_address, reserved_relative. unfold exhaustedPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
Lemma sort_op_41 b : ReservedRow (afterSucc b) sortOctets 41 5 (internSortPC b) (Call EmptyString).
Proof.
  shape.
  change ((if X64Words.eqb (add (offset (offset (afterSucc b) 41) 5) (W 118)) (internSortPC b)
    then Some (Call EmptyString,5%nat) else None) = Some (Call EmptyString,5%nat)).
  assert (Hit : add (offset (offset (afterSucc b) 41) 5) (W 118) = internSortPC b).
  { rewrite after_succ_address, reserved_relative. unfold internSortPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.

Theorem sort_rows b :
  CallRows b (afterSucc b) sortOctets 3 true (internSortPC b).
Proof.
  constructor.
  - constructor.
    + exact (sort_op_0 b).
    + exact (sort_op_5 b).
    + exact (sort_op_15 b).
    + exact (sort_op_20 b).
  - intro Used. exact (sort_op_26 b).
  - exact (sort_op_31 b).
  - exact (sort_op_35 b).
  - exact (sort_op_41 b).
Qed.

End X64RomSortBytes.
