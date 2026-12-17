(** check_a, checker.s lines 50011--50016. The 29 bytes at virtual
    addresses [0x1c2650,0x1c266d) have SHA-256
    e50211dc00181c33825302c90d4f3bcd3ea9185d6d7ef51cf4f67b8e71b49261.
    Start at the actual return address pushed by the fold CALL. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CheckerCallBytes
  X64RomBlockOps X64LinkedBlocks X64ReservedRows X64InstallCountBytes X64InstallFoldBytes X64CheckerGroup010.
Import ListNotations X64Words X64 X64Memory X64CheckerCallBytes
  X64RomBlockOps X64LinkedBlocks X64ReservedRows X64InstallCountBytes X64InstallFoldBytes.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64ParCompactBytes.

Definition compactPC b := W (b + 2338287).
Definition afterCompact b := offset (afterFold b) 29.
Definition compactOctets : list Z :=
  [72;137;68;36;32; 72;139;124;36;32; 76;139;4;36;
   73;131;238;1; 15;130;106;194;254;255; 232;130;135;7;0].

Lemma after_compact b : afterCompact b = W (b + 1844845).
Proof.
  unfold afterCompact. rewrite after_fold. unfold offset. rewrite U_W, W_add_mod. f_equal. lia.
Qed.

Lemma compact_piece :
  firstn 29 (skipn 55 (blockBytes X64CheckerBytes0100.linkedBlock)) = map B compactOctets.
Proof.
  change (firstn 29 (skipn 55 (List.concat X64CheckerBytes0100.rows)) = map B compactOctets).
  vm_compute. reflexivity.
Qed.
Lemma compact_slice b : LinkedSlice b (afterFold b) compactOctets.
Proof. exact (chunk100_slice b _ _ 55 29 (after_fold b) compact_piece). Qed.

Local Ltac shape := split; [reflexivity|split; [lia|]].
Lemma compact_op_0 b : ReservedRow (afterFold b) compactOctets 0 5 (W 0)
    (putLocal 4 RAX).
Proof. shape. reflexivity. Qed.
Lemma compact_op_5 b : ReservedRow (afterFold b) compactOctets 5 5 (W 0)
    (getLocal RDI 4).
Proof. shape. reflexivity. Qed.
Lemma compact_op_10 b : ReservedRow (afterFold b) compactOctets 10 4 (W 0)
    (getLocal R8 0).
Proof. shape. reflexivity. Qed.
Lemma compact_op_14 b : ReservedRow (afterFold b) compactOctets 14 4 (W 0)
    (Bin Sub (Reg R14) (Imm 1)).
Proof. shape. reflexivity. Qed.
Lemma compact_op_18 b : ReservedRow (afterFold b) compactOctets 18 6 (exhaustedPC b)
    (JumpIf CB EmptyString).
Proof.
  shape.
  change ((if X64Words.eqb (add (offset (offset (afterFold b) 18) 6) (W (-81302))) (exhaustedPC b)
    then Some (JumpIf CB EmptyString,6%nat) else None) = Some (JumpIf CB EmptyString,6%nat)).
  assert (Hit : add (offset (offset (afterFold b) 18) 6) (W (-81302)) = exhaustedPC b).
  { rewrite after_fold, reserved_relative. unfold exhaustedPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
Lemma compact_op_24 b : ReservedRow (afterFold b) compactOctets 24 5 (compactPC b)
    (Call EmptyString).
Proof.
  shape.
  change ((if X64Words.eqb (add (offset (offset (afterFold b) 24) 5) (W 493442)) (compactPC b)
    then Some (Call EmptyString,5%nat) else None) = Some (Call EmptyString,5%nat)).
  assert (Hit : add (offset (offset (afterFold b) 24) 5) (W 493442) = compactPC b).
  { rewrite after_fold, reserved_relative. unfold compactPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
End X64ParCompactBytes.
