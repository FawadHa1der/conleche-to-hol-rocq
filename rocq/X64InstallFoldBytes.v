(** check_a, checker.s lines 50005--50010. The 34 bytes at virtual
    addresses [0x1c262e,0x1c2650) have SHA-256
    a99eb196d3ffbf1307405aad868d80e1be18921f4cebe8ad86389c19bcf69266.
    Check both relative destinations against the relocated code. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CheckerCallBytes
  X64RomBlockOps X64LinkedBlocks X64ReservedRows X64InstallCountBytes X64CheckerGroup010.
Import ListNotations X64Words X64 X64Memory X64CheckerCallBytes
  X64RomBlockOps X64LinkedBlocks X64ReservedRows X64InstallCountBytes.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64InstallFoldBytes.

Definition foldPC b := W (b + 2112690).
Definition afterFold b := offset (installArgsPC b) 34.
Definition foldOctets : list Z :=
  [72;199;199;0;0;0;0; 76;139;68;36;24; 73;199;193;0;0;0;0;
   73;131;238;1; 15;130;135;194;254;255; 232;98;22;4;0].

Lemma after_fold b : afterFold b = W (b + 1844816).
Proof.
  unfold afterFold, installArgsPC, offset. rewrite U_W, W_add_mod. f_equal. lia.
Qed.

Lemma fold_piece :
  firstn 34 (skipn 21 (blockBytes X64CheckerBytes0100.linkedBlock)) = map B foldOctets.
Proof.
  change (firstn 34 (skipn 21 (List.concat X64CheckerBytes0100.rows)) = map B foldOctets).
  vm_compute. reflexivity.
Qed.
Lemma fold_slice b : LinkedSlice b (installArgsPC b) foldOctets.
Proof. exact (chunk100_slice b _ _ 21 34 eq_refl fold_piece). Qed.

Local Ltac shape := split; [reflexivity|split; [lia|]].
Lemma fold_op_0 b : ReservedRow (installArgsPC b) foldOctets 0 7 (W 0)
    (Mov64 (Reg RDI) (Imm 0)).
Proof. shape. reflexivity. Qed.
Lemma fold_op_7 b : ReservedRow (installArgsPC b) foldOctets 7 5 (W 0)
    (getLocal R8 3).
Proof. shape. reflexivity. Qed.
Lemma fold_op_12 b : ReservedRow (installArgsPC b) foldOctets 12 7 (W 0)
    (Mov64 (Reg R9) (Imm 0)).
Proof. shape. reflexivity. Qed.
Lemma fold_op_19 b : ReservedRow (installArgsPC b) foldOctets 19 4 (W 0)
    (Bin Sub (Reg R14) (Imm 1)).
Proof. shape. reflexivity. Qed.
Lemma fold_op_23 b : ReservedRow (installArgsPC b) foldOctets 23 6 (exhaustedPC b)
    (JumpIf CB EmptyString).
Proof.
  shape.
  change ((if X64Words.eqb (add (offset (offset (installArgsPC b) 23) 6) (W (-81273))) (exhaustedPC b)
    then Some (JumpIf CB EmptyString,6%nat) else None) = Some (JumpIf CB EmptyString,6%nat)).
  assert (Hit : add (offset (offset (installArgsPC b) 23) 6) (W (-81273)) = exhaustedPC b).
  { unfold installArgsPC. rewrite reserved_relative. unfold exhaustedPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
Lemma fold_op_29 b : ReservedRow (installArgsPC b) foldOctets 29 5 (foldPC b)
    (Call EmptyString).
Proof.
  shape.
  change ((if X64Words.eqb (add (offset (offset (installArgsPC b) 29) 5) (W 267874)) (foldPC b)
    then Some (Call EmptyString,5%nat) else None) = Some (Call EmptyString,5%nat)).
  assert (Hit : add (offset (offset (installArgsPC b) 29) 5) (W 267874) = foldPC b).
  { unfold installArgsPC. rewrite reserved_relative. unfold foldPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
End X64InstallFoldBytes.
