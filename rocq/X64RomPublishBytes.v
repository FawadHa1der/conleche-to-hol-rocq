(** Pinned checker.s lines 111731--111752. VA [0x206eda,0x206f50),
    file offset 0x205eda. SHA-256 of the 118 bytes
    c133518960eae109821d5a3b902df51cd0430411b9664b852ffbcf47074e354c.
    The row at +106 is decoded for coverage, but not executed on the
    successful path: the direct jump targets the stack release at +113. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CheckAPinBytes X64CheckerCallBytes
  X64RomBlockOps X64LinkedBlocks X64CheckerGroup022 X64ReservedRows X64RomSortBytes
  X64CodeOverlay X64InternalImage AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Memory X64CheckAPinBytes X64CheckerCallBytes
  X64RomBlockOps X64LinkedBlocks X64ReservedRows X64RomSortBytes
  X64CodeOverlay X64InternalImage AguaLCompilerLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomPublishBytes.

Definition publishOctets : list Z :=
  [72;137;68;36;32;
   72;184;0;0;0;0;1;0;0;0;
   72;59;68;36;32;
   15;134;231;121;250;255;
   72;139;68;36;8;
   73;139;143;96;4;0;0;
   72;137;129;160;1;0;0;
   72;139;68;36;16;
   73;139;143;96;4;0;0;
   72;137;129;168;1;0;0;
   72;139;68;36;32;
   73;139;143;96;4;0;0;
   72;137;129;176;1;0;0;
   73;139;135;96;4;0;0;
   72;199;0;1;0;0;0;
   72;199;192;0;0;0;0;
   235;7;
   72;199;192;0;0;0;0;
   72;131;196;40;
   195].
Definition publishPC b i := offset (afterSort b) i.
Definition PublishImage b m := Slice (afterSort b) publishOctets m.

Lemma publish_address b i : publishPC b i = W (b + 2125530 + Z.of_nat i).
Proof. unfold publishPC. rewrite after_sort_address. unfold offset. rewrite U_W, W_add_mod. reflexivity. Qed.

Lemma publish_piece :
  firstn 118 (skipn 1053 (blockBytes X64CheckerBytes0223.linkedBlock)) = map B publishOctets.
Proof.
  change (firstn 118 (skipn 1053 (List.concat X64CheckerBytes0223.rows)) = map B publishOctets).
  vm_compute. reflexivity.
Qed.

Theorem publish_image b m :
  0 <= b -> 2633170 + b < wordModulus ->
  LoadedImage (checkerImage b) m -> PublishImage b m.
Proof.
  exact (linked_slice b (afterSort b) publishOctets 1053 118
    (after_sort_address b) publish_piece m).
Qed.

Local Ltac shape := split; [reflexivity|split; [lia|]].
Lemma publish_op_0 b : ReservedRow (afterSort b) publishOctets 0 5 (W 0)
    (putLocal 4 RAX).
Proof. shape. reflexivity. Qed.
Lemma publish_op_5 b : ReservedRow (afterSort b) publishOctets 5 10 (W 0)
    (Mov64 (Reg RAX) (Imm 4294967296)).
Proof. shape. reflexivity. Qed.
Lemma publish_op_15 b : ReservedRow (afterSort b) publishOctets 15 5 (W 0)
    (cmpLocal 4).
Proof. shape. reflexivity. Qed.
Lemma publish_op_20 b : ReservedRow (afterSort b) publishOctets 20 6 (pinErrorPC b)
    (JumpIf CBE EmptyString).
Proof.
  shape.
  change ((if X64Words.eqb (add (offset (offset (afterSort b) 20) 6) (W (-362009))) (pinErrorPC b)
    then Some (JumpIf CBE EmptyString,6%nat) else None) = Some (JumpIf CBE EmptyString,6%nat)).
  assert (Hit : add (offset (offset (afterSort b) 20) 6) (W (-362009)) = (pinErrorPC b)).
  { rewrite after_sort_address, reserved_relative. unfold pinErrorPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
Lemma publish_op_26 b : ReservedRow (afterSort b) publishOctets 26 5 (W 0)
    (getLocal RAX 1).
Proof. shape. reflexivity. Qed.
Lemma publish_op_31 b : ReservedRow (afterSort b) publishOctets 31 7 (W 0)
    (Mov64 (Reg RCX) (RM (Mem (slot R15 1120)))).
Proof. shape. reflexivity. Qed.
Lemma publish_op_38 b : ReservedRow (afterSort b) publishOctets 38 7 (W 0)
    (Mov64 (Mem (slot RCX 416)) (RM (Reg RAX))).
Proof. shape. reflexivity. Qed.
Lemma publish_op_45 b : ReservedRow (afterSort b) publishOctets 45 5 (W 0)
    (getLocal RAX 2).
Proof. shape. reflexivity. Qed.
Lemma publish_op_50 b : ReservedRow (afterSort b) publishOctets 50 7 (W 0)
    (Mov64 (Reg RCX) (RM (Mem (slot R15 1120)))).
Proof. shape. reflexivity. Qed.
Lemma publish_op_57 b : ReservedRow (afterSort b) publishOctets 57 7 (W 0)
    (Mov64 (Mem (slot RCX 424)) (RM (Reg RAX))).
Proof. shape. reflexivity. Qed.
Lemma publish_op_64 b : ReservedRow (afterSort b) publishOctets 64 5 (W 0)
    (getLocal RAX 4).
Proof. shape. reflexivity. Qed.
Lemma publish_op_69 b : ReservedRow (afterSort b) publishOctets 69 7 (W 0)
    (Mov64 (Reg RCX) (RM (Mem (slot R15 1120)))).
Proof. shape. reflexivity. Qed.
Lemma publish_op_76 b : ReservedRow (afterSort b) publishOctets 76 7 (W 0)
    (Mov64 (Mem (slot RCX 432)) (RM (Reg RAX))).
Proof. shape. reflexivity. Qed.
Lemma publish_op_83 b : ReservedRow (afterSort b) publishOctets 83 7 (W 0)
    (Mov64 (Reg RAX) (RM (Mem (slot R15 1120)))).
Proof. shape. reflexivity. Qed.
Lemma publish_op_90 b : ReservedRow (afterSort b) publishOctets 90 7 (W 0)
    (Mov64 (Mem (slot RAX 0)) (Imm 1)).
Proof. shape. reflexivity. Qed.
Lemma publish_op_97 b : ReservedRow (afterSort b) publishOctets 97 7 (W 0)
    (Mov64 (Reg RAX) (Imm 0)).
Proof. shape. reflexivity. Qed.
Lemma publish_op_104 b : ReservedRow (afterSort b) publishOctets 104 2 (publishPC b 113)
    (Jump EmptyString).
Proof.
  shape.
  change ((if X64Words.eqb (add (offset (offset (afterSort b) 104) 2) (W 7)) (publishPC b 113)
    then Some (Jump EmptyString,2%nat) else None) = Some (Jump EmptyString,2%nat)).
  assert (Hit : add (offset (offset (afterSort b) 104) 2) (W 7) = (publishPC b 113)).
  { rewrite after_sort_address, reserved_relative. rewrite publish_address. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
Lemma publish_op_106 b : ReservedRow (afterSort b) publishOctets 106 7 (W 0)
    (Mov64 (Reg RAX) (Imm 0)).
Proof. shape. reflexivity. Qed.
Lemma publish_op_113 b : ReservedRow (afterSort b) publishOctets 113 4 (W 0)
    (Bin Add (Reg RSP) (Imm 40)).
Proof. shape. reflexivity. Qed.
Lemma publish_op_117 b : ReservedRow (afterSort b) publishOctets 117 1 (W 0)
    Ret.
Proof. shape. reflexivity. Qed.

Theorem publish_rows b : GuardRows b (afterSort b) publishOctets 4.
Proof.
  constructor.
  - exact (publish_op_0 b).
  - exact (publish_op_5 b).
  - exact (publish_op_15 b).
  - exact (publish_op_20 b).
Qed.

End X64RomPublishBytes.
