(** Exact ca_setup guards and tail from pinned Compiler/Abi.lean. Every
    operation is an existing x64 instruction; resource decline is explicit. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse AguaLCompilerLeaf AguaLCompileExpr AguaLAbiLayout AguaLAbiStores.
Import ListNotations X64Words X64 X64Parse AguaLCompilerLeaf AguaLCompileExpr AguaLAbiLayout AguaLAbiStores.
Open Scope string_scope.
Open Scope list_scope.
Module AguaLAbiStub.
Definition abiDeclineLabel := "ca_abi_decline".
Definition abiSetupLabel := "ca_setup".
Definition abiHead t := [Label abiSetupLabel;
  movRI RAX (W (Z.of_nat (abiNeed t)));Instruction (Cmp (Reg R9) (RM (Reg RAX)));Instruction (JumpIf CB abiDeclineLabel);
  Instruction (Cmp (Reg RSI) (Imm 0));Instruction (JumpIf CL abiDeclineLabel);
  Instruction (Cmp (Reg RCX) (Imm 0));Instruction (JumpIf CL abiDeclineLabel)].
Definition abiTail := [movRR RDI R8;movRI RSI (W (Z.of_nat abiFuelM));Instruction (Jump "ca_enter");
  Label abiDeclineLabel;movRI RAX (W 0);movRI RDX (W 1);Instruction Ret].
Definition abiStub t := abiHead t++storesCode 0 (abiVals t)++abiTail.
End AguaLAbiStub.
