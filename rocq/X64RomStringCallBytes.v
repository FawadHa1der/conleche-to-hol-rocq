(** Fuel test and CALL at the end of the first string alternative.
    Decode both relative targets from the in-memory checker. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CheckerCallBytes
  X64RomNameBytes X64RomChildBytes X64RomBlock.
Import ListNotations X64Words X64 X64Memory X64CheckerCallBytes
  X64RomNameBytes X64RomBlock.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomStringCallBytes.

Definition nstrPC b := W (b + 2123443).
Definition returnPC b := romNameOffset b 806.
Definition stringCallBytes : list Z := [
  73;131;238;1;
  15;130;54;184;245;255;
  232;18;54;251;255].
Definition stringCallBlock := MkBlock 791 stringCallBytes.

Lemma op_791 b : BlockRow stringCallBlock b 791 4 (W 0) (Bin Sub (Reg R14) (Imm 1)).
Proof. row_literal. Qed.
Lemma op_795 b : BlockRow stringCallBlock b 795 6 (exhaustedPC b) (JumpIf CB EmptyString).
Proof.
  row_shape.
  change ((if X64Words.eqb (add (offset (romNameOffset b 795) 6) (W (-673738))) (exhaustedPC b)
    then Some (JumpIf CB EmptyString,6%nat) else None) = Some (JumpIf CB EmptyString,6%nat)).
  assert (Hit : add (offset (romNameOffset b 795) 6) (W (-673738)) = exhaustedPC b).
  { rewrite X64RomChildBytes.displacement. unfold exhaustedPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
Lemma op_801 b : BlockRow stringCallBlock b 801 5 (nstrPC b) (Call EmptyString).
Proof.
  row_shape.
  change ((if X64Words.eqb (add (offset (romNameOffset b 801) 5) (W (-313838))) (nstrPC b)
    then Some (Call EmptyString,5%nat) else None) = Some (Call EmptyString,5%nat)).
  assert (Hit : add (offset (romNameOffset b 801) 5) (W (-313838)) = nstrPC b).
  { rewrite X64RomChildBytes.displacement. unfold nstrPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.

Lemma string_target b : RomNameFits b -> U (nstrPC b) = b + 2123443.
Proof. intros [Low High]. unfold nstrPC. rewrite U_W. apply Z.mod_small. lia. Qed.
Lemma string_return b : RomNameFits b -> U (returnPC b) = b + 2437281.
Proof.
  intro Fits. unfold returnPC. rewrite (proj2 (rom_name_addresses b Fits) 806%nat ltac:(lia)). lia.
Qed.
End X64RomStringCallBytes.
