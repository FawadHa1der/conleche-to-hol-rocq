(** checker.s lines 50017--50021. The 27 bytes [0x1c266d,0x1c2688)
    have SHA-256 c1c09e26490c7b321e3f6bd8a5ef571faeec792c26d97ec5dbf5236598bcea54.
    The short jump skips the unused zero result and reaches the same
    release and RET as the frontend rejection branch. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CheckerCallBytes
  X64RomBlockOps X64LinkedBlocks X64ReservedRows X64FrontDecisionBytes
  X64InstallCountBytes X64ParCompactBytes X64CheckerGroup010 AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Memory X64CheckerCallBytes
  X64RomBlockOps X64LinkedBlocks X64ReservedRows X64FrontDecisionBytes
  X64InstallCountBytes X64ParCompactBytes AguaLCompilerLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64CheckAResultBytes.

Definition resultOctets : list Z :=
  [72;137;68;36;16; 72;184;0;0;0;0;0;0;0;128;
   73;139;143;80;172;0;0; 72;1;200; 235;7].

Lemma result_piece :
  firstn 27 (skipn 84 (blockBytes X64CheckerBytes0100.linkedBlock)) = map B resultOctets.
Proof.
  change (firstn 27 (skipn 84 (List.concat X64CheckerBytes0100.rows)) = map B resultOctets).
  vm_compute. reflexivity.
Qed.
Lemma result_slice b : LinkedSlice b (afterCompact b) resultOctets.
Proof. exact (chunk100_slice b _ _ 84 27 (after_compact b) result_piece). Qed.

Local Ltac shape := split; [reflexivity|split; [lia|]].
Lemma result_op_0 b : ReservedRow (afterCompact b) resultOctets 0 5 (W 0)
    (putLocal 2 RAX).
Proof. shape. reflexivity. Qed.
Lemma result_op_5 b : ReservedRow (afterCompact b) resultOctets 5 10 (W 0)
    (Mov64 (Reg RAX) (Imm (-9223372036854775808))).
Proof. shape. reflexivity. Qed.
Lemma result_op_15 b : ReservedRow (afterCompact b) resultOctets 15 7 (W 0)
    (Mov64 (Reg RCX) (RM (Mem (slot R15 44112)))).
Proof. shape. reflexivity. Qed.
Lemma result_op_22 b : ReservedRow (afterCompact b) resultOctets 22 3 (W 0)
    (Bin Add (Reg RAX) (RM (Reg RCX))).
Proof. shape. reflexivity. Qed.
Lemma result_op_25 b : ReservedRow (afterCompact b) resultOctets 25 2 (returnPC b)
    (Jump EmptyString).
Proof.
  shape.
  change ((if X64Words.eqb (add (offset (offset (afterCompact b) 25) 2) (W 7)) (returnPC b)
    then Some (Jump EmptyString,2%nat) else None) = Some (Jump EmptyString,2%nat)).
  assert (Hit : add (offset (offset (afterCompact b) 25) 2) (W 7) = returnPC b).
  { rewrite after_compact, reserved_relative. unfold returnPC. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
End X64CheckAResultBytes.
