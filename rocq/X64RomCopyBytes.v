(** Copy8W loop, checker.s 181173–181184. Slot 13 holds the
    exclusive source limit. The JB target is the first MOVZX. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CheckAPinBytes
  X64RomNameBytes X64RomBlock X64RomBlockOps AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Memory X64CheckAPinBytes
  X64RomNameBytes X64RomBlock X64RomBlockOps AguaLCompilerLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomCopyBytes.


Definition copyBytes : list Z := [
  72;139;68;36;56;
  72;1;200;
  72;137;68;36;104;
  72;59;76;36;104;
  115;22;
  72;15;182;1;
  72;137;2;
  72;131;193;1;
  72;131;194;8;
  72;59;76;36;104;
  114;234].
Definition copyBlock := MkBlock 707 copyBytes.
Lemma copy_length : List.length copyBytes = 42%nat.
Proof. reflexivity. Qed.

Lemma op_707 b : BlockRow copyBlock b 707 5 (W 0) (getLocal RAX 7).
Proof. row_literal. Qed.
Lemma op_712 b : BlockRow copyBlock b 712 3 (W 0) (Bin Add (Reg RAX) (RM (Reg RCX))).
Proof. row_literal. Qed.
Lemma op_715 b : BlockRow copyBlock b 715 5 (W 0) (putLocal 13 RAX).
Proof. row_literal. Qed.
Lemma op_720 b : BlockRow copyBlock b 720 5 (W 0) (Cmp (Reg RCX) (RM (Mem (localAddr 13)))).
Proof. row_literal. Qed.
Lemma op_725 b : BlockRow copyBlock b 725 2 (romNameOffset b 749) (JumpIf CAE EmptyString).
Proof. row_relative constr:(22%Z). Qed.
Lemma op_727 b : BlockRow copyBlock b 727 4 (W 0) (MovZX8 RAX (slot RCX 0)).
Proof. row_literal. Qed.
Lemma op_731 b : BlockRow copyBlock b 731 3 (W 0) (Mov64 (Mem (slot RDX 0)) (RM (Reg RAX))).
Proof. row_literal. Qed.
Lemma op_734 b : BlockRow copyBlock b 734 4 (W 0) (Bin Add (Reg RCX) (Imm 1)).
Proof. row_literal. Qed.
Lemma op_738 b : BlockRow copyBlock b 738 4 (W 0) (Bin Add (Reg RDX) (Imm 8)).
Proof. row_literal. Qed.
Lemma op_742 b : BlockRow copyBlock b 742 5 (W 0) (Cmp (Reg RCX) (RM (Mem (localAddr 13)))).
Proof. row_literal. Qed.
Lemma op_747 b : BlockRow copyBlock b 747 2 (romNameOffset b 727) (JumpIf CB EmptyString).
Proof. row_relative constr:((-22)%Z). Qed.

End X64RomCopyBytes.
