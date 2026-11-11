(** Efficient, proved-equal emitter for the complete sequential entry.
    Binary offsets avoid materializing enormous unary region lengths. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse AguaLTable AguaLCompilerLeaf AguaLCompileExpr
  AguaLPhysicalLayout AguaLAbiLayout AguaLAbiStores AguaLAbiTail AguaLAbiBinaryValues AguaLAbiBinaryCode
  AguaLAbiGlobalInstruction AguaLAbiSequential AguaLAbiSequentialGlobals AguaLAbiSequentialExecute AguaLAbiSequentialBinary.
Import ListNotations X64Words X64 X64Parse AguaLTable AguaLCompilerLeaf AguaLCompileExpr AguaLPhysicalLayout
  AguaLAbiLayout AguaLAbiStores AguaLAbiTail AguaLAbiBinaryValues AguaLAbiBinaryCode AguaLAbiGlobalInstruction
  AguaLAbiSequential AguaLAbiSequentialGlobals AguaLAbiSequentialExecute AguaLAbiSequentialBinary.
Open Scope Z_scope.
Open Scope string_scope.
Open Scope list_scope.
Set Implicit Arguments.
Module AguaLAbiSequentialBinaryCode.
Definition seqEntryCodeZ t mode plo phi out hdrf ctlf hw :=
  [Label "ca_check_seq"]++storesCodeZ 0 (seqValuesZ t out hdrf ctlf hw)++
  [movMR (slot R8 (globOff t plo)) RSI;movMR (slot R8 (globOff t phi)) RDX;
   movRI RAX (W 2);movMR (slot R8 (globOff t mode)) RAX;
   movRR RDI R8;movRI RSI (W (2^62-2));Instruction (Jump "ca_enter")].
Theorem seq_entry_binary t base mode plo phi out hdrf ctlf hw :
  seqEntryCodeZ t mode plo phi out hdrf ctlf hw=seqEntryCode t base mode plo phi out hdrf ctlf hw.
Proof.
  unfold seqEntryCodeZ,seqEntryCode; rewrite seq_values_binary,(stores_code_binary 0).
  unfold seqGlobalsCode,abiGlobalWrite,setupEnterCode,setupEnterPrefix; rewrite abi_fuel_binary; reflexivity.
Qed.
Print Assumptions seq_entry_binary.
End AguaLAbiSequentialBinaryCode.
