(** The source and destination checks and pointer arithmetic for Copy8W.
    All rows in checker.s 181148–181172 execute on the first string. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CheckAPinBytes
  X64RomNameBytes X64RomBlock X64RomBlockOps AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Memory X64CheckAPinBytes
  X64RomNameBytes X64RomBlock X64RomBlockOps AguaLCompilerLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomCopyPrepBytes.


Definition prepBytes : list Z := [
  73;139;135;208;5;0;0;
  72;59;68;36;56;
  15;130;1;185;245;255;
  72;43;68;36;56;
  72;59;68;36;48;
  15;130;241;184;245;255;
  73;139;79;24;
  72;139;68;36;48;
  72;1;200;
  72;137;193;
  72;139;84;36;80;
  72;131;226;1;
  72;193;226;3;
  76;1;250;
  72;139;130;216;5;0;0;
  72;59;68;36;56;
  15;130;192;184;245;255;
  72;43;68;36;56;
  72;59;68;36;88;
  15;130;176;184;245;255;
  72;139;82;32;
  72;139;68;36;88;
  72;193;224;3;
  72;1;208;
  72;137;194].
Definition prepBlock := MkBlock 589 prepBytes.
Lemma prep_length : List.length prepBytes = 118%nat.
Proof. reflexivity. Qed.

Lemma op_589 b : BlockRow prepBlock b 589 7 (W 0) (Mov64 (Reg RAX) (RM (Mem (slot R15 1488)))).
Proof. row_literal. Qed.
Lemma op_596 b : BlockRow prepBlock b 596 5 (W 0) (cmpLocal 7).
Proof. row_literal. Qed.
Lemma op_601 b : BlockRow prepBlock b 601 6 (pinErrorPC b) (JumpIf CB EmptyString).
Proof. row_relative constr:((-673535)%Z). Qed.
Lemma op_607 b : BlockRow prepBlock b 607 5 (W 0) (Bin Sub (Reg RAX) (RM (Mem (localAddr 7)))).
Proof. row_literal. Qed.
Lemma op_612 b : BlockRow prepBlock b 612 5 (W 0) (cmpLocal 6).
Proof. row_literal. Qed.
Lemma op_617 b : BlockRow prepBlock b 617 6 (pinErrorPC b) (JumpIf CB EmptyString).
Proof. row_relative constr:((-673551)%Z). Qed.
Lemma op_623 b : BlockRow prepBlock b 623 4 (W 0) (Mov64 (Reg RCX) (RM (Mem (slot R15 24)))).
Proof. row_literal. Qed.
Lemma op_627 b : BlockRow prepBlock b 627 5 (W 0) (getLocal RAX 6).
Proof. row_literal. Qed.
Lemma op_632 b : BlockRow prepBlock b 632 3 (W 0) (Bin Add (Reg RAX) (RM (Reg RCX))).
Proof. row_literal. Qed.
Lemma op_635 b : BlockRow prepBlock b 635 3 (W 0) (Mov64 (Reg RCX) (RM (Reg RAX))).
Proof. row_literal. Qed.
Lemma op_638 b : BlockRow prepBlock b 638 5 (W 0) (getLocal RDX 10).
Proof. row_literal. Qed.
Lemma op_643 b : BlockRow prepBlock b 643 4 (W 0) (Bin And (Reg RDX) (Imm 1)).
Proof. row_literal. Qed.
Lemma op_647 b : BlockRow prepBlock b 647 4 (W 0) (Shift Shl (Reg RDX) (CImm 3)).
Proof. row_literal. Qed.
Lemma op_651 b : BlockRow prepBlock b 651 3 (W 0) (Bin Add (Reg RDX) (RM (Reg R15))).
Proof. row_literal. Qed.
Lemma op_654 b : BlockRow prepBlock b 654 7 (W 0) (Mov64 (Reg RAX) (RM (Mem (slot RDX 1496)))).
Proof. row_literal. Qed.
Lemma op_661 b : BlockRow prepBlock b 661 5 (W 0) (cmpLocal 7).
Proof. row_literal. Qed.
Lemma op_666 b : BlockRow prepBlock b 666 6 (pinErrorPC b) (JumpIf CB EmptyString).
Proof. row_relative constr:((-673600)%Z). Qed.
Lemma op_672 b : BlockRow prepBlock b 672 5 (W 0) (Bin Sub (Reg RAX) (RM (Mem (localAddr 7)))).
Proof. row_literal. Qed.
Lemma op_677 b : BlockRow prepBlock b 677 5 (W 0) (cmpLocal 11).
Proof. row_literal. Qed.
Lemma op_682 b : BlockRow prepBlock b 682 6 (pinErrorPC b) (JumpIf CB EmptyString).
Proof. row_relative constr:((-673616)%Z). Qed.
Lemma op_688 b : BlockRow prepBlock b 688 4 (W 0) (Mov64 (Reg RDX) (RM (Mem (slot RDX 32)))).
Proof. row_literal. Qed.
Lemma op_692 b : BlockRow prepBlock b 692 5 (W 0) (getLocal RAX 11).
Proof. row_literal. Qed.
Lemma op_697 b : BlockRow prepBlock b 697 4 (W 0) (Shift Shl (Reg RAX) (CImm 3)).
Proof. row_literal. Qed.
Lemma op_701 b : BlockRow prepBlock b 701 3 (W 0) (Bin Add (Reg RAX) (RM (Reg RDX))).
Proof. row_literal. Qed.
Lemma op_704 b : BlockRow prepBlock b 704 3 (W 0) (Mov64 (Reg RDX) (RM (Reg RAX))).
Proof. row_literal. Qed.

End X64RomCopyPrepBytes.
