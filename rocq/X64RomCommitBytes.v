(** Update the parent cursor then prepare the three intern_nstr arguments.
    The call's fuel decrement and control transfer are still pending. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CheckAPinBytes
  X64RomNameBytes X64RomBlock X64RomBlockOps AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Memory X64CheckAPinBytes
  X64RomNameBytes X64RomBlock X64RomBlockOps AguaLCompilerLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomCommitBytes.

Definition commitBytes : list Z := [
  72;139;68;36;64;
  72;3;68;36;56;
  73;137;135;64;168;0;0;
  72;139;68;36;64;
  72;137;68;36;40;
  72;139;124;36;16;
  76;139;68;36;40;
  76;139;76;36;32].
Definition commitBlock := MkBlock 749 commitBytes.
Lemma commit_length : List.length commitBytes = 42%nat.
Proof. reflexivity. Qed.

Lemma op_749 b : BlockRow commitBlock b 749 5 (W 0) (getLocal RAX 8).
Proof. row_literal. Qed.
Lemma op_754 b : BlockRow commitBlock b 754 5 (W 0) (addLocal 7).
Proof. row_literal. Qed.
Lemma op_759 b : BlockRow commitBlock b 759 7 (W 0) (Mov64 (Mem (slot R15 43072)) (RM (Reg RAX))).
Proof. row_literal. Qed.
Lemma op_766 b : BlockRow commitBlock b 766 5 (W 0) (getLocal RAX 8).
Proof. row_literal. Qed.
Lemma op_771 b : BlockRow commitBlock b 771 5 (W 0) (putLocal 5 RAX).
Proof. row_literal. Qed.
Lemma op_776 b : BlockRow commitBlock b 776 5 (W 0) (getLocal RDI 2).
Proof. row_literal. Qed.
Lemma op_781 b : BlockRow commitBlock b 781 5 (W 0) (getLocal R8 5).
Proof. row_literal. Qed.
Lemma op_786 b : BlockRow commitBlock b 786 5 (W 0) (getLocal R9 4).
Proof. row_literal. Qed.

End X64RomCommitBytes.
